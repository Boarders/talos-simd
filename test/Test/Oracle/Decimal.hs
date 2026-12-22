{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE UnboxedTuples #-}

-- | Reference oracle tests for "Data.Talos.Simd.Number.Decimal"
-- ('digitPairByte#', 'hexDigitByte#', 'word64Digits', 'writeWord64Digits',
-- 'writeWord64Auto', 'writeWord64Auto#', 'writeInt64Auto', 'writeInt64Auto#',
-- 'word64DecPrim', 'int64DecPrim', 'finiteDoubleRyuPrim',
-- 'encodeWord64Builder', 'encodeInt64Builder', 'isNonFiniteDouble#',
-- 'encodeDoubleBuilder', 'encodeDoubleBuilderWith', 'encodeFloatBuilder',
-- 'encodeFloatBuilderWith').
module Test.Oracle.Decimal
  ( decimalOracleTests
  ) where

import qualified Data.ByteString as BS
import qualified Data.ByteString.Builder as BSB
import Data.ByteString.Builder.Extra (toLazyByteStringWith, untrimmedStrategy)
import qualified Data.ByteString.Builder.Prim as BP
import qualified Data.ByteString.Char8 as BS8
import qualified Data.ByteString.Internal as BSI
import qualified Data.ByteString.Lazy as BSL
import Data.Talos.Simd.Number.Decimal
  ( digitPairByte#
  , encodeDoubleBuilder
  , encodeDoubleBuilderWith
  , encodeFloatBuilder
  , encodeFloatBuilderWith
  , encodeInt64Builder
  , encodeStaticAddr#
  , encodeWord64Builder
  , finiteDoubleRyuPrim
  , hexDigitByte#
  , int64DecPrim
  , isNonFiniteDouble#
  , word64DecPrim
  , word64Digits
  , writeInt64Auto
  , writeInt64Auto#
  , writeWord64Auto
  , writeWord64Auto#
  , writeWord64Digits
  )
import Data.Talos.Simd.Number.Ryu (formatDoubleRyu)
import Foreign.Ptr (minusPtr)
import GHC.Exts (Double(..), Int(..))
import GHC.Float (castWord32ToFloat, castWord64ToDouble)
import GHC.IO (IO(..), unsafePerformIO)
import GHC.Int (Int64(..))
import GHC.Ptr (Ptr(..))
import GHC.Word (Word64(..), Word8(..))
import Hedgehog (Gen, Property, forAll, property, withTests, (===))
import qualified Hedgehog.Gen as Gen
import qualified Hedgehog.Range as Range
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (assertEqual, testCase)
import Test.Tasty.Hedgehog (testProperty)

runWithChunk :: Int -> BSB.Builder -> BS.ByteString
runWithChunk chunkSize b =
  BSL.toStrict $
    toLazyByteStringWith (untrimmedStrategy chunkSize chunkSize) BSL.empty b

--------------------------------------------------------------------------------
-- Exhaustive table, direct writer & boundary checks
--------------------------------------------------------------------------------

tableTests :: TestTree
tableTests = testGroup "Exhaustive Lookup Table, Direct Ptr & Boundary Checks"
  [ testCase "digitPairByte# exact for all 00..99" $ do
      mapM_ (\n -> do
        let !(I# o0#) = n * 2
            !(I# o1#) = n * 2 + 1
            actual    = BS.pack [W8# (digitPairByte# o0#), W8# (digitPairByte# o1#)]
            expected  = BS8.pack (if n < 10 then '0' : show n else show n)
        assertEqual ("pair " ++ show n) expected actual
        ) [0 .. 99 :: Int]
  , testCase "hexDigitByte# exact for all 0..15" $ do
      let expected = "0123456789abcdef"
          actual   = BS.pack [W8# (hexDigitByte# i#) | I# i# <- [0 .. 15]]
      assertEqual "hex digits" expected actual
  , testCase "word64Digits exact across all 20 powers-of-10 boundaries" $ do
      let pows = [10 ^ k :: Word64 | k <- [0 .. 19 :: Int]]
          vals = [0, 1, maxBound - 1, maxBound]
                 ++ concat [[p - 1, p, p + 1] | p <- pows, p > 0]
      mapM_ (\w -> assertEqual ("digits " ++ show w) (length (show w)) (word64Digits w)) vals
  , testCase "isNonFiniteDouble# on NaNs, Infinities, and extreme finite Doubles" $ do
      let check lbl d expNF =
            let !(D# d#) = d
            in assertEqual lbl expNF (isNonFiniteDouble# d#)
      check "qNaN"      (0.0 / 0.0) True
      check "sNaN bits" (castWord64ToDouble 0x7FF0000000000001) True
      check "neg NaN"   (castWord64ToDouble 0xFFF8000000000000) True
      check "+Inf"      (1.0 / 0.0) True
      check "-Inf"      (-1.0 / 0.0) True
      check "+maxFin"   (castWord64ToDouble 0x7FEFFFFFFFFFFFFF) False
      check "-maxFin"   (castWord64ToDouble 0xFFEFFFFFFFFFFFFF) False
      check "+0.0"      0.0 False
      check "-0.0"      (-0.0) False
      check "minPos"    (castWord64ToDouble 1) False
  , testCase "encodeDoubleBuilder / encodeDoubleBuilderWith with 3 distinct non-finite builders" $ do
      let nanB    = encodeStaticAddr# "NAN"# 3#
          posInfB = encodeStaticAddr# "PINF"# 4#
          negInfB = encodeStaticAddr# "NINF"# 4#
          toCustom = runWithChunk 26 . encodeDoubleBuilderWith nanB posInfB negInfB
          toIeee   = runWithChunk 26 . encodeDoubleBuilder
      assertEqual "IEEE NaN"    "NaN"       (toIeee (0.0 / 0.0))
      assertEqual "IEEE +Inf"   "Infinity"  (toIeee (1.0 / 0.0))
      assertEqual "IEEE -Inf"   "-Infinity" (toIeee (-1.0 / 0.0))
      assertEqual "Custom NaN"  "NAN"       (toCustom (0.0 / 0.0))
      assertEqual "Custom +Inf" "PINF"      (toCustom (1.0 / 0.0))
      assertEqual "Custom -Inf" "NINF"      (toCustom (-1.0 / 0.0))
      assertEqual "Custom fin"  "5.5"       (toCustom 5.5)
  , testCase "encodeFloatBuilder / encodeFloatBuilderWith with 3 distinct non-finite builders" $ do
      let nanB    = encodeStaticAddr# "NAN"# 3#
          posInfB = encodeStaticAddr# "PINF"# 4#
          negInfB = encodeStaticAddr# "NINF"# 4#
          toCustom = runWithChunk 26 . encodeFloatBuilderWith nanB posInfB negInfB
          toIeee   = runWithChunk 26 . encodeFloatBuilder
      assertEqual "IEEE NaN"    "NaN"       (toIeee (0.0 / 0.0))
      assertEqual "IEEE +Inf"   "Infinity"  (toIeee (1.0 / 0.0))
      assertEqual "IEEE -Inf"   "-Infinity" (toIeee (-1.0 / 0.0))
      assertEqual "Custom NaN"  "NAN"       (toCustom (0.0 / 0.0))
      assertEqual "Custom +Inf" "PINF"      (toCustom (1.0 / 0.0))
      assertEqual "Custom -Inf" "NINF"      (toCustom (-1.0 / 0.0))
      assertEqual "Custom fin"  "5.5"       (toCustom 5.5)
  , testCase "BoundedPrim composition (word64DecPrim, int64DecPrim, finiteDoubleRyuPrim)" $ do
      let b = BP.primBounded word64DecPrim 1781
           <> BSB.char7 ','
           <> BP.primBounded int64DecPrim (-315)
           <> BSB.char7 ','
           <> BP.primBounded finiteDoubleRyuPrim 5.5
      assertEqual "fused tuple" "1781,-315,5.5" (runWithChunk 26 b)
  ]

--------------------------------------------------------------------------------
-- Properties
--------------------------------------------------------------------------------

genBoundaryWord64 :: Gen Word64
genBoundaryWord64 = Gen.frequency
  [ (40, Gen.word64 Range.constantBounded)
  , (30, Gen.word64 (Range.linear 0 100000))
  , (30, Gen.element
      [ 0, 1, 9, 10, 99, 100, 999, 1000, 9999, 10000
      , 99999999, 100000000, 9999999999999999, 10000000000000000
      , 9999999999999999999, 10000000000000000000, maxBound - 1, maxBound
      ])
  ]

genBoundaryInt64 :: Gen Int64
genBoundaryInt64 = Gen.frequency
  [ (40, Gen.int64 Range.constantBounded)
  , (30, Gen.int64 (Range.linear (-100000) 100000))
  , (30, Gen.element
      [ minBound, minBound + 1, -1000000000000000000, -100000000, -10000
      , -1000, -100, -99, -10, -9, -1, 0, 1, 9, 10, 99, 100, 999, 1000
      , 9999, 10000, 99999999, 100000000, 1000000000000000000
      , maxBound - 1, maxBound
      ])
  ]

prop_word64Digits_oracle :: Property
prop_word64Digits_oracle = withTests 1000 $ property $ do
  w <- forAll genBoundaryWord64
  word64Digits w === length (show w)

prop_directWord64Writers_oracle :: Property
prop_directWord64Writers_oracle = withTests 600 $ property $ do
  w@(W64# w#) <- forAll genBoundaryWord64
  let expected = BS8.pack (show w)
      byDigits = unsafePerformIO $ BSI.createUptoN 20 $ \p -> do
        endP <- writeWord64Digits p (word64Digits w) w
        pure (endP `minusPtr` p)
      byAuto = unsafePerformIO $ BSI.createUptoN 20 $ \p -> do
        endP <- writeWord64Auto p w
        pure (endP `minusPtr` p)
      byAutoHash = unsafePerformIO $ BSI.createUptoN 20 $ \p@(Ptr op#) -> do
        endP <- IO $ \s -> case writeWord64Auto# op# w# s of
                             (# s', op'# #) -> (# s', Ptr op'# #)
        pure (endP `minusPtr` p)
  byDigits   === expected
  byAuto     === expected
  byAutoHash === expected

prop_directInt64Writers_oracle :: Property
prop_directInt64Writers_oracle = withTests 600 $ property $ do
  n@(I64# n#) <- forAll genBoundaryInt64
  let expected = BS8.pack (show n)
      byAuto = unsafePerformIO $ BSI.createUptoN 20 $ \p -> do
        endP <- writeInt64Auto p n
        pure (endP `minusPtr` p)
      byAutoHash = unsafePerformIO $ BSI.createUptoN 20 $ \p@(Ptr op#) -> do
        endP <- IO $ \s -> case writeInt64Auto# op# n# s of
                             (# s', op'# #) -> (# s', Ptr op'# #)
        pure (endP `minusPtr` p)
  byAuto     === expected
  byAutoHash === expected

-- | Prefix with 0..23 bytes so 'bufferFull' fires mid-chunk on every chunk size!
prop_encodeWord64Builder_oracle :: Property
prop_encodeWord64Builder_oracle = withTests 1000 $ property $ do
  w         <- forAll genBoundaryWord64
  w2        <- forAll genBoundaryWord64
  prefLen   <- forAll (Gen.int (Range.linear 0 23))
  chunkSize <- forAll (Gen.element [20, 21, 24, 32, 4096])
  let pref = BS.replicate prefLen 0x58
      b = BSB.byteString pref <> encodeWord64Builder w <> BSB.char7 ',' <> encodeWord64Builder w2
  runWithChunk chunkSize b === (pref <> BS8.pack (show w ++ "," ++ show w2))

prop_encodeInt64Builder_oracle :: Property
prop_encodeInt64Builder_oracle = withTests 1000 $ property $ do
  n         <- forAll genBoundaryInt64
  n2        <- forAll genBoundaryInt64
  prefLen   <- forAll (Gen.int (Range.linear 0 23))
  chunkSize <- forAll (Gen.element [20, 21, 24, 32, 4096])
  let pref = BS.replicate prefLen 0x58
      b = BSB.byteString pref <> encodeInt64Builder n <> BSB.char7 ',' <> encodeInt64Builder n2
  runWithChunk chunkSize b === (pref <> BS8.pack (show n ++ "," ++ show n2))

prop_encodeDoubleBuilder_oracle :: Property
prop_encodeDoubleBuilder_oracle = withTests 1000 $ property $ do
  bits      <- forAll (Gen.word64 Range.constantBounded)
  bits2     <- forAll (Gen.word64 Range.constantBounded)
  prefLen   <- forAll (Gen.int (Range.linear 0 27))
  chunkSize <- forAll (Gen.element [26, 27, 28, 32, 64, 4096])
  let d1   = castWord64ToDouble bits
      d2   = castWord64ToDouble bits2
      pref = BS.replicate prefLen 0x58
      b    = BSB.byteString pref <> encodeDoubleBuilder d1 <> BSB.char7 ',' <> encodeDoubleBuilder d2
  runWithChunk chunkSize b === (pref <> formatDoubleRyu d1 <> "," <> formatDoubleRyu d2)

prop_encodeFloatBuilder_oracle :: Property
prop_encodeFloatBuilder_oracle = withTests 800 $ property $ do
  bits <- forAll $ Gen.frequency
    [ (70, Gen.word32 Range.constantBounded)
    , (30, Gen.element
        [ 0x00000000 -- +0.0
        , 0x80000000 -- -0.0
        , 0x00000001 -- minPos subnormal
        , 0x007FFFFF -- max subnormal
        , 0x00800000 -- minNormal
        , 0x7F7FFFFF -- maxFinite
        , 0xFF7FFFFF -- -maxFinite
        , 0x7F800000 -- +Inf
        , 0xFF800000 -- -Inf
        , 0x7FC00000 -- qNaN
        , 0xFFC00001 -- neg NaN
        ])
    ]
  prefLen   <- forAll (Gen.int (Range.linear 0 27))
  chunkSize <- forAll (Gen.element [26, 27, 32, 4096])
  let f    = castWord32ToFloat bits
      pref = BS.replicate prefLen 0x58
      expectedIeee
        | isNaN f               = "NaN"
        | isInfinite f && f > 0 = "Infinity"
        | isInfinite f          = "-Infinity"
        | otherwise             = BSL.toStrict (BSB.toLazyByteString (BSB.floatDec f))
      expectedCustom
        | isNaN f               = "NAN"
        | isInfinite f && f > 0 = "PINF"
        | isInfinite f          = "NINF"
        | otherwise             = expectedIeee
      customB = encodeFloatBuilderWith
                  (encodeStaticAddr# "NAN"# 3#)
                  (encodeStaticAddr# "PINF"# 4#)
                  (encodeStaticAddr# "NINF"# 4#) f
  runWithChunk chunkSize (BSB.byteString pref <> encodeFloatBuilder f) === (pref <> expectedIeee)
  runWithChunk chunkSize (BSB.byteString pref <> customB)              === (pref <> expectedCustom)

decimalOracleTests :: TestTree
decimalOracleTests = testGroup "Decimal (2-digit tables, direct Ptr, BoundedPrim & Builder encoders)"
  [ tableTests
  , testProperty "word64Digits vs length . show"                            prop_word64Digits_oracle
  , testProperty "writeWord64Digits / writeWord64Auto{,#} vs show"          prop_directWord64Writers_oracle
  , testProperty "writeInt64Auto{,#} vs show (incl. minBound)"              prop_directInt64Writers_oracle
  , testProperty "encodeWord64Builder vs show (mid-chunk bufferFull)"       prop_encodeWord64Builder_oracle
  , testProperty "encodeInt64Builder vs show (mid-chunk bufferFull)"        prop_encodeInt64Builder_oracle
  , testProperty "encodeDoubleBuilder vs formatDoubleRyu (mid-chunk 26B+)"  prop_encodeDoubleBuilder_oracle
  , testProperty "encodeFloatBuilder{,With} vs BSB.floatDec (all bitpats)"  prop_encodeFloatBuilder_oracle
  ]
