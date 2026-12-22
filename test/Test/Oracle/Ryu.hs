{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE UnboxedTuples #-}

-- | Independent mathematical specification oracle for "Data.Talos.Simd.Number.Ryu"
-- ('writeDoubleRyu', 'writeDoubleRyu#', 'formatDoubleRyu').
--
-- For every tested finite IEEE-754 'Double' (subnormals, powers of 2, powers
-- of 10, fixed\/scientific crossover boundaries, @±0.0@, @±minPos@,
-- @±maxFinite@, and dense random bit patterns across all 2047 finite exponents):
--
-- 1. Output length is in @[1, 26]@ (within the documented 26-byte buffer bound).
-- 2. Output parses strictly as a valid decimal or scientific notation literal
--    matching the exact sign bit (including @"-0.0"@ vs @"0.0"@).
-- 3. **Exact bit-for-bit round-trip**: converting the parsed decimal via our
--    independent exact 'Rational' IEEE-754 oracle ('oracleRationalToDoubleBits')
--    reproduces the **exact original 'Word64' bit pattern**.
-- 4. **Shortest & closest (ties-to-even) proof**: stripping trailing decimal
--    zeros from the formatted mantissa, neither @floor(m / 10) * 10^(e+1)@ nor
--    @(floor(m / 10) + 1) * 10^(e+1)@ rounds back to the same 'Double', and
--    among any same-length neighbors @(m ± 1) * 10^e@ that also round back,
--    @m * 10^e@ is closest to @|d|@ (with even @m@ on exact distance ties).
module Test.Oracle.Ryu
  ( ryuOracleTests
  ) where

import Data.Bits (bit, shiftL, shiftR, testBit, (.&.), (.|.))
import qualified Data.ByteString as BS
import qualified Data.ByteString.Char8 as BS8
import qualified Data.ByteString.Internal as BSI
import Data.Char (isDigit)
import Data.Ratio ((%))
import Data.Talos.Simd.Number.EiselLemire (computeDoubleEL)
import Data.Talos.Simd.Number.Ryu (formatDoubleRyu, writeDoubleRyu, writeDoubleRyu#)
import Data.Word (Word64)
import Foreign.Ptr (minusPtr)
import GHC.Exts (Double(..))
import GHC.Float (castDoubleToWord64, castWord64ToDouble)
import GHC.IO (IO(..), unsafePerformIO)
import GHC.Ptr (Ptr(..))
import Hedgehog (Gen, Property, annotate, failure, forAll, property, withTests)
import qualified Hedgehog.Gen as Gen
import qualified Hedgehog.Range as Range
import Test.Oracle.EiselLemire (oracleRationalToDoubleBits)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (assertEqual, testCase)
import Test.Tasty.Hedgehog (testProperty)

--------------------------------------------------------------------------------
-- Strict decimal / scientific syntax parser (independent spec checker)
--------------------------------------------------------------------------------

-- | Parse Ryu output into @(isNeg, significandInteger, exp10)@.
-- Enforces strict syntax: optional '-', digits, optional ('.' digits),
-- optional ('e' optional '-' digits).
parseRyuDecimal :: BS.ByteString -> Maybe (Bool, Integer, Int)
parseRyuDecimal bs0 = do
  let s0 = BS8.unpack bs0
  (isNeg, s1) <- case s0 of
    ('-' : rest) -> Just (True, rest)
    rest         -> Just (False, rest)
  let (intPart, s2) = span isDigit s1
  if null intPart then Nothing else pure ()
  -- Reject redundant leading zeros like "00" or "01"
  case intPart of
    ('0' : _ : _) -> Nothing
    _             -> pure ()
  (fracPart, s3) <- case s2 of
    ('.' : rest) ->
      let (f, r) = span isDigit rest
      in if null f then Nothing else Just (f, r)
    rest -> Just ("", rest)
  (expPart, s4) <- case s3 of
    ('e' : '-' : rest) -> do
      let (eDigs, r) = span isDigit rest
      if null eDigs then Nothing else Just (negate (read eDigs), r)
    ('e' : rest) -> do
      let (eDigs, r) = span isDigit rest
      if null eDigs then Nothing else Just (read eDigs, r)
    rest -> Just (0, rest)
  if not (null s4) then Nothing else pure ()
  let allDigits = intPart ++ fracPart
      sig       = read allDigits :: Integer
      exp10     = expPart - length fracPart
  Just (isNeg, sig, exp10)

-- | Strip trailing decimal zeros from a positive integer mantissa, adjusting exp10.
stripTrailingZeros :: Integer -> Int -> (Integer, Int)
stripTrailingZeros 0 _ = (0, 0)
stripTrailingZeros m e =
  case quotRem m 10 of
    (q, 0) -> stripTrailingZeros q (e + 1)
    _      -> (m, e)

-- | Run 'writeDoubleRyu' directly into a 26-byte buffer and return exact bytes.
runWriteDoubleRyu :: Double -> BS.ByteString
runWriteDoubleRyu d = unsafePerformIO $
  BSI.createUptoN 26 $ \ptr -> do
    endPtr <- writeDoubleRyu ptr d
    pure (endPtr `minusPtr` ptr)

-- | Run unboxed 'writeDoubleRyu#' directly into a 26-byte buffer.
runWriteDoubleRyuUnboxed :: Double -> BS.ByteString
runWriteDoubleRyuUnboxed (D# d#) = unsafePerformIO $
  BSI.createUptoN 26 $ \ptr@(Ptr op#) -> do
    endPtr <- IO $ \s -> case writeDoubleRyu# op# d# s of
                           (# s', op'# #) -> (# s', Ptr op'# #)
    pure (endPtr `minusPtr` ptr)

-- | Exact rational magnitude @|d|@ of a finite IEEE-754 binary64 bit pattern.
exactAbsRational :: Word64 -> Rational
exactAbsRational bits =
  let expBits  = fromIntegral (shiftR bits 52 .&. 0x7FF) :: Int
      mantBits = bits .&. 0x000FFFFFFFFFFFFF
      scale2 k x = if k >= 0 then x * (bit k % 1) else x * (1 % bit (negate k))
  in if expBits == 0
       then scale2 (-1074) (toInteger mantBits % 1)
       else scale2 (expBits - 1075) (toInteger (bit 52 .|. mantBits) % 1)

-- | Verify all 4 Ryu specification invariants for a finite Double given as raw Word64 bits.
verifyFiniteDouble :: Word64 -> Either String ()
verifyFiniteDouble bits = do
  let d   = castWord64ToDouble bits
      bs  = runWriteDoubleRyu d
      bs2 = formatDoubleRyu d
      expSign = testBit bits 63
      magBits = bits .&. 0x7FFFFFFFFFFFFFFF
  if bs /= bs2
    then Left ("formatDoubleRyu /= writeDoubleRyu: " ++ show (bs, bs2))
    else pure ()
  if BS.length bs < 1 || BS.length bs > 26
    then Left ("length out of [1,26]: " ++ show bs)
    else pure ()
  (isNeg, sig, exp10) <- case parseRyuDecimal bs of
    Nothing -> Left ("invalid syntax: " ++ show bs)
    Just x  -> Right x
  if isNeg /= expSign
    then Left ("sign mismatch on " ++ show bs ++ " for bits " ++ show bits)
    else pure ()
  if magBits == 0
    then
      if sig == 0
        then Right ()
        else Left ("zero formatted as non-zero: " ++ show bs)
    else do
      -- 1. Exact bit-for-bit round-trip via independent Rational IEEE-754 oracle
      let r = (sig % 1) * ((10 :: Rational) ^^ exp10)
      case oracleRationalToDoubleBits r isNeg of
        Just rtBits | rtBits == bits -> pure ()
        other -> Left ("round-trip mismatch for " ++ show bs ++ ": expected " ++ show bits ++ ", got " ++ show other)
      -- 1b. Cross-check: Eisel-Lemire round-trips every Ryu output bit-for-bit!
      if sig <= toInteger (maxBound :: Word64) && exp10 >= -342 && exp10 <= 308
        then case fmap castDoubleToWord64 (computeDoubleEL (fromInteger sig) exp10 isNeg) of
          Just elBits | elBits == bits -> pure ()
          other -> Left ("Ryu->EiselLemire bit mismatch for " ++ show bs ++ ": expected " ++ show bits ++ ", got " ++ show other)
        else pure ()
      -- 2. Shortest representation check: removing one trailing significant digit
      --    (either truncating or rounding up) must NOT round back to the same Double!
      let (m0, e0) = stripTrailingZeros sig exp10
      if m0 >= 10
        then do
          let q  = m0 `div` 10
              rLo = (q % 1) * ((10 :: Rational) ^^ (e0 + 1))
              rHi = ((q + 1) % 1) * ((10 :: Rational) ^^ (e0 + 1))
          case oracleRationalToDoubleBits rLo isNeg of
            Just b | b == bits -> Left ("NOT shortest (floor shorter works) for " ++ show bs)
            _                  -> pure ()
          case oracleRationalToDoubleBits rHi isNeg of
            Just b | b == bits -> Left ("NOT shortest (ceil shorter works) for " ++ show bs)
            _                  -> pure ()
        else pure ()
      -- 3. Closest & ties-to-even optimality among same-length neighbors (m0 ± 1) * 10^e0
      let exactD = exactAbsRational bits
          distCur = abs (r - exactD)
          checkNeighbor mN
            | mN <= 0   = Right ()
            | otherwise =
                let rN = (mN % 1) * ((10 :: Rational) ^^ e0)
                in case oracleRationalToDoubleBits rN isNeg of
                     Just b | b == bits ->
                       let distN = abs (rN - exactD)
                       in case compare distCur distN of
                            GT -> Left ("NOT closest (neighbor " ++ show mN ++ "e" ++ show e0 ++ " closer) for " ++ show bs)
                            EQ -> if even m0
                                    then Right ()
                                    else Left ("NOT ties-to-even (odd " ++ show m0 ++ " ties with " ++ show mN ++ ") for " ++ show bs)
                            LT -> Right ()
                     _ -> Right ()
      checkNeighbor (m0 - 1)
      checkNeighbor (m0 + 1)

--------------------------------------------------------------------------------
-- Generators covering full finite IEEE-754 binary64 domain
--------------------------------------------------------------------------------

mkDoubleBits :: Bool -> Word64 -> Word64 -> Word64
mkDoubleBits isNeg expBits mantBits =
  (if isNeg then bit 63 else 0)
  .|. shiftL (expBits .&. 0x7FF) 52
  .|. (mantBits .&. 0x000FFFFFFFFFFFFF)

-- | Finite IEEE-754 binary64 bit patterns covering all 2047 finite exponents
-- (subnormals, boundary exponents, powers of 2, ULP neighbors, and uniform bits).
genFiniteDoubleBits :: Gen Word64
genFiniteDoubleBits = Gen.frequency
  [ (35, do
      -- Uniform exponent in 0..2046, uniform 52-bit mantissa, random sign
      isNeg <- Gen.bool
      expB  <- Gen.word64 (Range.linear 0 2046)
      mantB <- Gen.word64 (Range.linear 0 0x000FFFFFFFFFFFFF)
      pure (mkDoubleBits isNeg expB mantB))
  , (20, do
      -- Subnormals (exp == 0)
      isNeg <- Gen.bool
      mantB <- Gen.frequency
        [ (50, Gen.word64 (Range.linear 0 0x000FFFFFFFFFFFFF))
        , (25, Gen.word64 (Range.linear 0 1000))
        , (25, Gen.word64 (Range.linear (0x000FFFFFFFFFFFFF - 1000) 0x000FFFFFFFFFFFFF))
        ]
      pure (mkDoubleBits isNeg 0 mantB))
  , (15, do
      -- Powers of 2 and their +-1..3 ULP neighbors across all exponents
      isNeg <- Gen.bool
      expB  <- Gen.word64 (Range.linear 1 2046)
      delta <- Gen.int (Range.linear (-3) 3)
      let base = mkDoubleBits False expB 0
          adj  = fromIntegral (max 0 (min 0x7FEFFFFFFFFFFFFF (fromIntegral base + fromIntegral delta :: Integer)))
      pure (if isNeg then adj .|. bit 63 else adj))
  , (15, do
      -- Powers of 10 and +-1 ULP neighbors (exercises Ryu's exact-divisibility path!)
      isNeg <- Gen.bool
      p10   <- Gen.int (Range.linear (-323) 308)
      delta <- Gen.int (Range.linear (-2) 2)
      let d0 = (10.0 :: Double) ^^ p10
          b0 = castDoubleToWord64 d0 .&. 0x7FFFFFFFFFFFFFFF
          b1 = fromIntegral (max 0 (min 0x7FEFFFFFFFFFFFFF (fromIntegral b0 + fromIntegral delta :: Integer)))
      pure (if isNeg then b1 .|. bit 63 else b1))
  , (15, do
      -- Fixed/scientific crossover zone & clean decimal integers
      isNeg <- Gen.bool
      val <- Gen.choice
        [ fromIntegral <$> Gen.int64 (Range.linear 0 10000000000000000)
        , (\k -> fromIntegral k / 1e4) <$> Gen.int (Range.linear 1 100000)
        , (\k -> fromIntegral k / 1e5) <$> Gen.int (Range.linear 1 100)
        , Gen.element
            [ 0.0, 1e-5, 9.999999999999999e-5, 1e-4, 0.1, 0.2, 0.3, 0.5, 1.0
            , 1e15, 9.999999999999999e15, 1e16, 1e17, 1e22, 1e23
            , 2.2250738585072009e-308, 2.2250738585072014e-308
            , 1.7976931348623157e308
            ]
        ]
      let b0 = castDoubleToWord64 val .&. 0x7FFFFFFFFFFFFFFF
      pure (if isNeg then b0 .|. bit 63 else b0))
  ]

--------------------------------------------------------------------------------
-- Properties & unit tests
--------------------------------------------------------------------------------

prop_ryu_roundTrip_and_shortest :: Property
prop_ryu_roundTrip_and_shortest = withTests 3000 $ property $ do
  bits <- forAll genFiniteDoubleBits
  case verifyFiniteDouble bits of
    Right () -> pure ()
    Left err -> do
      annotate err
      failure

-- | Exhaustively verify all 2047 powers of 2 (both signs) and +-1 ULP neighbors.
ryuPowersOfTwoTests :: TestTree
ryuPowersOfTwoTests = testCase "all 2047 powers of 2 and +-1 ULP neighbors" $ do
  let allBits =
        [ mkDoubleBits isNeg expB mantB
        | isNeg <- [False, True]
        , expB  <- [0 .. 2046]
        , mantB <- [0, 1, 0x000FFFFFFFFFFFFF]
        ]
      failures = [(b, err) | b <- allBits, Left err <- [verifyFiniteDouble b]]
  assertEqual "zero failures" [] (take 5 failures)

-- | Exhaustively verify all powers of 10 from 10^-323 to 10^308 (both signs).
ryuPowersOfTenTests :: TestTree
ryuPowersOfTenTests = testCase "all powers of 10 (10^-323 .. 10^308, both signs)" $ do
  let allBits =
        [ let b = castDoubleToWord64 ((10.0 :: Double) ^^ p) .&. 0x7FFFFFFFFFFFFFFF
          in if isNeg then b .|. bit 63 else b
        | isNeg <- [False, True]
        , p     <- [-323 .. 308 :: Int]
        ]
      failures = [(b, err) | b <- allBits, Left err <- [verifyFiniteDouble b]]
  assertEqual "zero failures" [] (take 5 failures)

-- | Verify special formatting rules (signed zero, fixed/scientific crossover, non-finite, writeDoubleRyu#).
ryuSpecialTests :: TestTree
ryuSpecialTests = testGroup "Special Values & Crossover Boundaries"
  [ testCase "+0.0"             $ assertEqual "" "0.0"                      (formatDoubleRyu 0.0)
  , testCase "-0.0"             $ assertEqual "" "-0.0"                     (formatDoubleRyu (-0.0))
  , testCase "1.0"              $ assertEqual "" "1.0"                      (formatDoubleRyu 1.0)
  , testCase "-1.0"             $ assertEqual "" "-1.0"                     (formatDoubleRyu (-1.0))
  , testCase "0.1"              $ assertEqual "" "0.1"                      (formatDoubleRyu 0.1)
  , testCase "9.999999999999999e-5 (sci edge)" $ assertEqual "" "9.999999999999999e-5" (formatDoubleRyu 9.999999999999999e-5)
  , testCase "0.0001 (fixed edge)"             $ assertEqual "" "0.0001"    (formatDoubleRyu 1e-4)
  , testCase "1e-5"             $ assertEqual "" "1e-5"                     (formatDoubleRyu 1e-5)
  , testCase "1e15"             $ assertEqual "" "1000000000000000.0"       (formatDoubleRyu 1e15)
  , testCase "9999999999999998.0 (largest Double < 1e16, fixed edge)" $ assertEqual "" "9999999999999998.0" (formatDoubleRyu 9999999999999998.0)
  , testCase "1e16 (sci edge)"  $ assertEqual "" "1e16"                     (formatDoubleRyu 1e16)
  , testCase "minPos"           $ assertEqual "" "5e-324"                   (formatDoubleRyu (castWord64ToDouble 1))
  , testCase "maxSubnormal"     $ assertEqual "" "2.225073858507201e-308"   (formatDoubleRyu (castWord64ToDouble 0x000FFFFFFFFFFFFF))
  , testCase "minNormal"        $ assertEqual "" "2.2250738585072014e-308"  (formatDoubleRyu (castWord64ToDouble 0x0010000000000000))
  , testCase "maxFinite"        $ assertEqual "" "1.7976931348623157e308"   (formatDoubleRyu (castWord64ToDouble 0x7FEFFFFFFFFFFFFF))
  , testCase "-maxFinite"       $ assertEqual "" "-1.7976931348623157e308"  (formatDoubleRyu (castWord64ToDouble 0xFFEFFFFFFFFFFFFF))
  , testCase "writeDoubleRyu# direct unboxed" $ do
      mapM_ (\d -> assertEqual (show d) (formatDoubleRyu d) (runWriteDoubleRyuUnboxed d))
        [0.0, -0.0, 5.5, -1781.25, 1e-4, 9.999999999999999e-5, 1e16, castWord64ToDouble 1, castWord64ToDouble 0xFFEFFFFFFFFFFFFF]
  , testCase "NaN"              $ assertEqual "" "NaN"                      (formatDoubleRyu (0.0 / 0.0))
  , testCase "neg qNaN"         $ assertEqual "" "NaN"                      (formatDoubleRyu (castWord64ToDouble 0xFFF8000000000000))
  , testCase "sNaN payload"     $ assertEqual "" "NaN"                      (formatDoubleRyu (castWord64ToDouble 0x7FF0000000000001))
  , testCase "+Infinity"        $ assertEqual "" "Infinity"                 (formatDoubleRyu (1.0 / 0.0))
  , testCase "-Infinity"        $ assertEqual "" "-Infinity"                (formatDoubleRyu (-1.0 / 0.0))
  ]

ryuOracleTests :: TestTree
ryuOracleTests = testGroup "Ryu d2s (writeDoubleRyu vs exact Rational round-trip & shortest oracle)"
  [ ryuSpecialTests
  , ryuPowersOfTwoTests
  , ryuPowersOfTenTests
  , testProperty "random finite Double bit patterns: syntax + exact round-trip + shortest" prop_ryu_roundTrip_and_shortest
  ]
