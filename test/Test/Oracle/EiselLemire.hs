{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE UnboxedSums #-}

-- | Exact 'Data.Ratio.Rational' -> IEEE-754 binary64 round-to-nearest-even
-- oracle for "Data.Talos.Simd.Number.EiselLemire" ('computeDoubleEL#',
-- 'computeDoubleEL').
--
-- Compares raw IEEE-754 'Word64' bit patterns ('castDoubleToWord64') so
-- signed zeros (@+0.0@ vs @-0.0@), subnormal LSBs, and exact halfway ties are
-- verified bit-for-bit across the entire domain.
module Test.Oracle.EiselLemire
  ( oracleRationalToDoubleBits
  , oracleDecimalToDoubleBits
  , eiselLemireOracleTests
  ) where

import Data.Bits (bit, countLeadingZeros, shiftL, shiftR, (.&.), (.|.))
import Data.Ratio (denominator, numerator, (%))
import Data.Talos.Simd.Number.EiselLemire (computeDoubleEL, computeDoubleEL#)
import GHC.Exts (Double(..), Int(..))
import GHC.Float (castDoubleToWord64)
import GHC.Word (Word64(..))
import Hedgehog (Gen, Property, annotate, forAll, property, withTests, (===))
import qualified Hedgehog.Gen as Gen
import qualified Hedgehog.Range as Range
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (assertBool, assertEqual, testCase)
import Test.Tasty.Hedgehog (testProperty)

--------------------------------------------------------------------------------
-- Exact Rational -> IEEE-754 binary64 round-to-nearest-even oracle
--------------------------------------------------------------------------------

-- | Round a non-negative 'Rational' to the nearest 'Integer', ties to even.
roundHalfToEven :: Rational -> Integer
roundHalfToEven r =
  let n = numerator r
      d = denominator r
      (q, rem') = quotRem n d
  in case compare (2 * rem') d of
       LT -> q
       GT -> q + 1
       EQ -> if even q then q else q + 1

-- | Exact floor(log2 n) for a positive 'Integer' @n > 0@ (pure, zero extra deps).
ilog2Pos :: Integer -> Int
ilog2Pos n0 = go 0 n0
  where
    go !acc !n
      | n < 2     = acc
      | otherwise = go (acc + 1) (shiftR n 1)

-- | Exact floor(log2 r) for a strictly positive 'Rational' @r > 0@.
floorLog2Rat :: Rational -> Int
floorLog2Rat r =
  let n  = numerator r
      d  = denominator r
      e0 = ilog2Pos n - ilog2Pos d
      -- Adjust by at most 1 because log2(n/d) is within [floor(log2 n)-floor(log2 d)-1, ...]
      p  = if e0 >= 0
             then (bit e0 % 1)
             else (1 % bit (negate e0))
  in if r < p
       then e0 - 1
       else if r >= 2 * p
         then e0 + 1
         else e0

-- | Scale a 'Rational' by @2^k@ using exact integer arithmetic.
scalePow2 :: Int -> Rational -> Rational
scalePow2 k r
  | k >= 0    = r * (bit k % 1)
  | otherwise = r * (1 % bit (negate k))

-- | Convert a non-negative exact 'Rational' @r >= 0@ and sign bit @isNeg@ to
-- exact IEEE-754 binary64 'Word64' bits under round-to-nearest-even.
-- Returns 'Nothing' iff @r@ overflows past the maximum finite 'Double'.
oracleRationalToDoubleBits :: Rational -> Bool -> Maybe Word64
oracleRationalToDoubleBits r isNeg
  | r == 0    = Just signBit
  | r < minNormal =
      -- Subnormal range: multiples of 2^-1074
      let m = roundHalfToEven (scalePow2 1074 r)
      in if m == 0
           then Just signBit
           else if m == bit 52
             -- Rounded up to smallest normal 2^-1022
             then Just (signBit .|. shiftL 1 52)
             else Just (signBit .|. fromIntegral m)
  | otherwise =
      -- Normal range: 2^e <= r < 2^(e+1)
      let e  = floorLog2Rat r
          m0 = roundHalfToEven (scalePow2 (52 - e) r)
          (e', m') =
            if m0 == bit 53
              then (e + 1, bit 52)
              else (e, m0)
      in if e' > 1023
           then Nothing
           else
             let biasedExp = fromIntegral (e' + 1023) :: Word64
                 mantBits  = fromIntegral (m' - bit 52) :: Word64
             in Just (signBit .|. shiftL biasedExp 52 .|. mantBits)
  where
    signBit :: Word64
    signBit = if isNeg then bit 63 else 0

    minNormal :: Rational
    minNormal = 1 % bit 1022

-- | Exact oracle for @(-1)^isNeg * mant * 10^power@.
oracleDecimalToDoubleBits :: Word64 -> Int -> Bool -> Maybe Word64
oracleDecimalToDoubleBits 0 _ isNeg = Just (if isNeg then bit 63 else 0)
oracleDecimalToDoubleBits mant power isNeg =
  let r = (toInteger mant % 1) * ((10 :: Rational) ^^ power)
  in oracleRationalToDoubleBits r isNeg

--------------------------------------------------------------------------------
-- Fast wrapper returning raw Word64 bits
--------------------------------------------------------------------------------

runComputeDoubleELBits :: Word64 -> Int -> Bool -> Maybe Word64
runComputeDoubleELBits (W64# w0) (I# pow#) isNeg =
  let !neg# = if isNeg then 1# else 0#
  in case computeDoubleEL# w0 pow# neg# of
       (# _ | #)  -> Nothing
       (# | d# #) -> Just (castDoubleToWord64 (D# d#))

--------------------------------------------------------------------------------
-- Generators covering full domain & pathological cases
--------------------------------------------------------------------------------

max19Digit :: Word64
max19Digit = 9999999999999999999

-- | Mantissas spanning 1..19 decimal digits with dense coverage of digit
-- boundaries, powers of 2, powers of 5, and uniform values.
genMant19 :: Gen Word64
genMant19 = Gen.frequency
  [ (40, Gen.word64 (Range.linear 1 max19Digit))
  , (30, do
      -- Pick a uniform digit length 1..19 so short and medium mantissas are equally tested
      digits <- Gen.int (Range.linear 1 19)
      let lo = if digits == 1 then 1 else 10 ^ (digits - 1)
          hi = 10 ^ digits - 1
      Gen.word64 (Range.linear lo hi))
  , (15, Gen.word64 (Range.linear 1 1000))
  , (15, Gen.element
      [ 1, 2, 5, 9, 10, 99, 100, 999, 1000
      , 9007199254740991 -- 2^53 - 1
      , 9007199254740992 -- 2^53
      , 9007199254740993 -- 2^53 + 1
      , 18014398509481983 -- 2^54 - 1
      , 18014398509481984 -- 2^54
      , 18014398509481985 -- 2^54 + 1
      , 1000000000000000000
      , max19Digit - 1
      , max19Digit
      ])
  ]

-- | Generate exact IEEE-754 halfway ties @(2m + 1) * 2^(e - 1) = mant * 10^p@
-- across all powers @-4 <= p <= 23@ where 1..19-digit ties exist!
genExactHalfwayTie :: Gen (Word64, Int, Bool)
genExactHalfwayTie = do
  isNeg <- Gen.bool
  Gen.choice
    [ do
        -- Negative power p in [-4 .. -1]:
        -- Choose k = -p in [1..4], pick an odd 54-bit integer (2m+1) in [2^53+1, 2^54-1]
        -- divisible by 1, then mant = (2m+1) * 5^k (fits in Word64 when k <= 4 and m chosen appropriately!)
        k <- Gen.int (Range.linear 1 4)
        let pow5 = 5 ^ k :: Integer
            maxOdd = min (bit 54 - 1) (toInteger max19Digit `div` pow5)
            minOdd = bit 53 + 1
        mHalf <- Gen.integral (Range.linear (minOdd `div` 2) ((maxOdd - 1) `div` 2))
        let odd54 = 2 * mHalf + 1
            mant  = fromInteger (odd54 * pow5) :: Word64
        pure (mant, negate k, isNeg)
    , do
        -- Non-negative power p in [0 .. 23]:
        -- mant * 5^p must be an odd 54-bit integer (2m+1) in [2^53+1, 2^54-1] (up to a power of 2).
        -- Specifically: pick p in [0..23], then 5^p < 2^54; choose odd multiplier q such that
        -- 2^53 < q * 5^p < 2^54 (or scaled by 2^s so it stays in 1..19 digits).
        p <- Gen.int (Range.linear 0 23)
        let pow5 = 5 ^ p :: Integer
            qMin = (bit 53 `div` pow5) + 1
            qMax = (bit 54 - 1) `div` pow5
            -- Ensure q is odd so q * 5^p is odd -> exact halfway tie!
            oddLo = if odd qMin then qMin else qMin + 1
            oddHi = if odd qMax then qMax else qMax - 1
        q <- if oddLo <= oddHi
               then (\x -> 2 * x + 1) <$> Gen.integral (Range.linear (oddLo `div` 2) (oddHi `div` 2))
               else pure 1
        -- Optionally multiply by a small power of 2 while keeping mant <= max19Digit
        s <- Gen.int (Range.linear 0 4)
        let mantCand = q * bit s
            mant = fromInteger (if mantCand <= toInteger max19Digit then mantCand else q) :: Word64
        pure (mant, p, isNeg)
    ]

--------------------------------------------------------------------------------
-- Properties
--------------------------------------------------------------------------------

-- | Full 1..19-digit domain across [-342, +308] and both signs.
prop_eiselLemire_fullDomain :: Property
prop_eiselLemire_fullDomain = withTests 2000 $ property $ do
  mant  <- forAll genMant19
  power <- forAll $ Gen.frequency
    [ (60, Gen.int (Range.linear (-342) 308))
    , (20, Gen.int (Range.linear (-342) (-305))) -- subnormal & underflow zone
    , (10, Gen.int (Range.linear (-4) 23))       -- exact halfway tie zone
    , (10, Gen.int (Range.linear 288 308))       -- overflow boundary zone
    ]
  isNeg <- forAll Gen.bool
  runComputeDoubleELBits mant power isNeg
    === oracleDecimalToDoubleBits mant power isNeg

-- | Full Word64 mantissa range (1 .. maxBound :: Word64) across [-342, +308].
prop_eiselLemire_fullWord64 :: Property
prop_eiselLemire_fullWord64 = withTests 1500 $ property $ do
  mant  <- forAll (Gen.word64 (Range.linear 1 maxBound))
  power <- forAll (Gen.int (Range.linear (-342) 308))
  isNeg <- forAll Gen.bool
  runComputeDoubleELBits mant power isNeg
    === oracleDecimalToDoubleBits mant power isNeg

-- | Exact halfway ties across -4 <= power <= 23 (verifying round-to-nearest-even!).
prop_eiselLemire_exactHalfwayTies :: Property
prop_eiselLemire_exactHalfwayTies = withTests 1500 $ property $ do
  (mant, power, isNeg) <- forAll genExactHalfwayTie
  annotate ("mant=" ++ show mant ++ " power=" ++ show power ++ " isNeg=" ++ show isNeg)
  runComputeDoubleELBits mant power isNeg
    === oracleDecimalToDoubleBits mant power isNeg

-- | Subnormal and underflow boundary stress (power in [-342, -305]).
prop_eiselLemire_subnormals :: Property
prop_eiselLemire_subnormals = withTests 1500 $ property $ do
  mant  <- forAll genMant19
  power <- forAll (Gen.int (Range.linear (-342) (-305)))
  isNeg <- forAll Gen.bool
  runComputeDoubleELBits mant power isNeg
    === oracleDecimalToDoubleBits mant power isNeg

-- | Overflow boundary stress near max finite Double (1.7976931348623157e308).
prop_eiselLemire_overflowBoundary :: Property
prop_eiselLemire_overflowBoundary = withTests 1000 $ property $ do
  -- Target values right around 1.7976931348623157e308 .. 1.7976931348623160e308
  base  <- forAll (Gen.word64 (Range.linear 1797693134862315000 1797693134862317000))
  isNeg <- forAll Gen.bool
  runComputeDoubleELBits base 290 isNeg
    === oracleDecimalToDoubleBits base 290 isNeg

-- | Safe boxed wrapper 'computeDoubleEL' handles zero, underflow (< -342), and overflow (> 308).
prop_computeDoubleEL_wrapper :: Property
prop_computeDoubleEL_wrapper = withTests 500 $ property $ do
  mant  <- forAll (Gen.frequency [(15, pure 0), (85, genMant19)])
  power <- forAll (Gen.frequency
    [ (70, Gen.int (Range.linear (-342) 308))
    , (15, Gen.int (Range.linear (-1000) (-343)))
    , (15, Gen.int (Range.linear 309 1000))
    ])
  isNeg <- forAll Gen.bool
  let actual = fmap castDoubleToWord64 (computeDoubleEL mant power isNeg)
      expected
        | mant == 0     = Just (if isNeg then bit 63 else 0)
        | power < -342  = Just (if isNeg then bit 63 else 0)
        | power > 308   = Nothing
        | otherwise     = oracleDecimalToDoubleBits mant power isNeg
  actual === expected

--------------------------------------------------------------------------------
-- 192-bit refinement branch ((hi0 .&. 0x1FF) == 0x1FF) helper & tests
--------------------------------------------------------------------------------

-- | Compute the normalized 128-bit power-of-5 entry @(hi, lo)@ for @q@ matching
-- Eisel-Lemire's table so tests can deterministically target the 192-bit
-- refinement branch @(hi0 .&. 0x1FF) == 0x1FF@ (both carry=0 and carry=1).
oraclePow5Norm128 :: Int -> (Word64, Word64)
oraclePow5Norm128 q
  | q >= 0 =
      let v = (5 :: Integer) ^ q
          b = ilog2Pos v + 1
          s = if b >= 128 then shiftR v (b - 128) else shiftL v (128 - b)
      in (fromInteger (shiftR s 64), fromInteger (s .&. 0xFFFFFFFFFFFFFFFF))
  | otherwise =
      let denom = (5 :: Integer) ^ negate q
          k = ilog2Pos denom + 128
          num = bit k
          (qu, rm) = quotRem num denom
          -- Normalized so bit 127 is set, rounded UP (ceil)
          ceilVal = if rm == 0 then qu else qu + 1
          s = if ceilVal >= bit 128 then shiftR ceilVal 1 else ceilVal
      in (fromInteger (shiftR s 64), fromInteger (s .&. 0xFFFFFFFFFFFFFFFF))

classifyRefinement :: Word64 -> Int -> Maybe Bool
classifyRefinement w0 power =
  let (pHi, pLo) = oraclePow5Norm128 power
      iNorm = shiftL w0 (countLeadingZeros w0)
      prod0 = toInteger iNorm * toInteger pHi
      hi0   = fromInteger (shiftR prod0 64) :: Word64
      lo0   = fromInteger (prod0 .&. 0xFFFFFFFFFFFFFFFF) :: Word64
  in if (hi0 .&. 0x1FF) == 0x1FF
       then
         let prod1 = toInteger iNorm * toInteger pLo
             hi1   = fromInteger (shiftR prod1 64) :: Word64
             carry = toInteger lo0 + toInteger hi1 >= bit 64
         in Just carry
       else Nothing

eiselLemireRefinementTest :: TestTree
eiselLemireRefinementTest = testCase "192-bit refinement branch ((hi0 .&. 0x1FF) == 0x1FF, carry=0 & carry=1)" $ do
  let powers = [-342, -324, -100, -4, -1, 0, 1, 23, 100, 290, 308 :: Int]
      findHits p =
        [ (m, p, c)
        | k <- [1 .. 8000 :: Word64]
        , let m = k * 2862933555777941757 + 1
        , Just c <- [classifyRefinement m p]
        ]
      allHits = concatMap (take 12 . findHits) powers
      hasCarry0 = any (\(_, _, c) -> not c) allHits
      hasCarry1 = any (\(_, _, c) -> c) allHits
  assertBool "found carry=0 refinement cases" hasCarry0
  assertBool "found carry=1 refinement cases" hasCarry1
  mapM_ (\(m, p, c) ->
    mapM_ (\isNeg ->
      assertEqual ("refine m=" ++ show m ++ " p=" ++ show p ++ " carry=" ++ show c ++ " neg=" ++ show isNeg)
        (oracleDecimalToDoubleBits m p isNeg)
        (runComputeDoubleELBits m p isNeg)
      ) [False, True]
    ) allHits

--------------------------------------------------------------------------------
-- Targeted regression / spec boundary unit tests
--------------------------------------------------------------------------------

eiselLemireBoundaryTests :: TestTree
eiselLemireBoundaryTests = testGroup "IEEE-754 Spec Boundaries"
  [ mkCase "min subnormal 5e-324"             5 (-324) False
  , mkCase "neg min subnormal -5e-324"        5 (-324) True
  , mkCase "just above half min subnormal"    2470328229206232721 (-342) False
  , mkCase "just below half min subnormal"    2470328229206232720 (-342) False
  , mkCase "underflow to +0.0"                1 (-342) False
  , mkCase "underflow to -0.0"                1 (-342) True
  , mkCase "shiftAmt=53/54 subnormal edge A"  1 (-323) False
  , mkCase "shiftAmt=53/54 subnormal edge B"  5 (-325) False
  , mkCase "shiftAmt=63/64 subnormal edge A"  1 (-330) False
  , mkCase "shiftAmt=63/64 subnormal edge B"  1 (-340) False
  , mkCase "largest subnormal"                2225073858507200889 (-326) False
  , mkCase "subnormal->normal boundary tie"   2225073858507201136 (-326) False
  , mkCase "smallest normal"                  2225073858507201383 (-326) False
  , mkCase "max finite Double"                17976931348623157 292 False
  , mkCase "max finite just below overflow"   1797693134862315807 290 False
  , mkCase "first overflow to +Inf"           1797693134862315808 290 False
  , mkCase "first neg overflow to -Inf"       1797693134862315808 290 True
  , mkCase "neg max finite Double"            17976931348623157 292 True
  , mkCase "maxBound Word64 at p=-342"        maxBound (-342) False
  , mkCase "maxBound Word64 at p=-324"        maxBound (-324) False
  , mkCase "maxBound Word64 at p=0"           maxBound 0 False
  , mkCase "maxBound Word64 at p=289"         maxBound 289 False
  , mkCase "maxBound Word64 at p=308"         maxBound 308 False
  , mkCase "exact halfway tie even LSB (p=0, 2^53+1)"  9007199254740993 0 False
  , mkCase "exact halfway tie odd LSB (p=0, 2^53+3)"   9007199254740995 0 False
  , mkCase "exact halfway tie even LSB (p=0, 2^54+2)" 18014398509481986 0 False
  , mkCase "exact halfway tie odd LSB (p=0, 2^54+6)"  18014398509481990 0 False
  , mkCase "exact halfway tie (p=-4)"         5629499534213125625 (-4) False
  , mkCase "exact halfway tie odd LSB (p=-1)" 45071389933763895 (-1) False
  , mkCase "exact halfway tie even LSB (p=-1)" 45071389933763885 (-1) False
  , mkCase "exact halfway tie odd LSB (p=-2)" 225356949668819475 (-2) False
  , mkCase "exact halfway tie even LSB (p=-2)" 225356949668819425 (-2) False
  , mkCase "exact halfway tie odd LSB (p=-3)" 1126784748344097375 (-3) False
  , mkCase "exact halfway tie even LSB (p=-3)" 1126784748344097125 (-3) False
  , mkCase "exact halfway tie (p=23)"         1 23 False
  , mkCase "1.0 exact"                        1 0 False
  , mkCase "-1.0 exact"                       1 0 True
  ]
  where
    mkCase label mant pow isNeg = testCase label $
      assertEqual label
        (oracleDecimalToDoubleBits mant pow isNeg)
        (runComputeDoubleELBits mant pow isNeg)

eiselLemireOracleTests :: TestTree
eiselLemireOracleTests = testGroup "Eisel-Lemire (computeDoubleEL# vs exact Rational IEEE-754 oracle)"
  [ eiselLemireBoundaryTests
  , eiselLemireRefinementTest
  , testProperty "full 1..19-digit domain [-342, +308] (bit-exact)" prop_eiselLemire_fullDomain
  , testProperty "full Word64 mantissa range [-342, +308] (bit-exact)" prop_eiselLemire_fullWord64
  , testProperty "exact halfway ties in [-4, +23] (round-to-even)" prop_eiselLemire_exactHalfwayTies
  , testProperty "subnormal & underflow boundary [-342, -305]" prop_eiselLemire_subnormals
  , testProperty "overflow boundary near 1.7976931348623157e308" prop_eiselLemire_overflowBoundary
  , testProperty "safe boxed computeDoubleEL wrapper" prop_computeDoubleEL_wrapper
  ]
