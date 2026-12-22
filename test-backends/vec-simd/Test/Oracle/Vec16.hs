{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE UnboxedTuples #-}

-- | Readable byte-by-byte 16B and 64B reference oracles for every native
-- 128-bit SIMD primitive in "Data.Talos.Simd.Vec16" (active under @+simd@).
module Test.Oracle.Vec16
  ( vec16OracleTests
  ) where

import Data.Bits (setBit, shiftL, (.|.))
import Data.List (findIndex)
import Data.Maybe (fromMaybe)
import Data.Talos.Simd.BitLogic (w64#)
import Data.Talos.Simd.Swar (combine8#, eqByte8#, splat64W8#)
import Data.Talos.Simd.Vec16
  ( anyHighBit4x16#
  , anyMatch16#
  , bitMask16#
  , eqByte16#
  , eqVec16#
  , finishPairMasks#
  , finishSingleMask#
  , firstMatchIndex16#
  , matchCtrl16#
  , pairOr#
  , reduce4to16#
  , simdAvailable
  , splat16#
  , splat16W8#
  , unpackMask16#
  , zeroToMask16#
  )
import GHC.Exts
  ( Int(..)
  , Word(..)
  , Word8X16#
  , packWord8X16#
  , unpackWord8X16#
  )
import GHC.Word (Word64(..), Word8(..))
import Hedgehog (Gen, Property, forAll, property, withTests, (===))
import qualified Hedgehog.Gen as Gen
import qualified Hedgehog.Range as Range
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (assertBool, assertEqual, testCase)
import Test.Tasty.Hedgehog (testProperty)

--------------------------------------------------------------------------------
-- Pack / unpack helpers between [Word8] (len 16) and Word8X16#
--------------------------------------------------------------------------------

withVec16 :: [Word8] -> (Word8X16# -> a) -> a
withVec16
  [ W8# b0,  W8# b1,  W8# b2,  W8# b3
  , W8# b4,  W8# b5,  W8# b6,  W8# b7
  , W8# b8,  W8# b9,  W8# b10, W8# b11
  , W8# b12, W8# b13, W8# b14, W8# b15
  ] k =
  k (packWord8X16#
      (# b0, b1, b2, b3, b4, b5, b6, b7
       , b8, b9, b10, b11, b12, b13, b14, b15 #))
withVec16 _ _ = error "withVec16: expected exactly 16 bytes"

unpackVec16 :: Word8X16# -> [Word8]
unpackVec16 v =
  case unpackWord8X16# v of
    (# b0, b1, b2, b3, b4, b5, b6, b7
     , b8, b9, b10, b11, b12, b13, b14, b15 #) ->
      [ W8# b0, W8# b1, W8# b2, W8# b3
      , W8# b4, W8# b5, W8# b6, W8# b7
      , W8# b8, W8# b9, W8# b10, W8# b11
      , W8# b12, W8# b13, W8# b14, W8# b15
      ]

pack8Bytes :: [Word8] -> Word64
pack8Bytes bs =
  foldl (\acc (i, b) -> acc .|. shiftL (fromIntegral b) (i * 8)) 0 (zip [0 .. 7] bs)

oracleMask64 :: [Bool] -> Word64
oracleMask64 flags =
  foldl (\acc (i, f) -> if f then setBit acc i else acc) 0 (zip [0 .. 63] flags)

--------------------------------------------------------------------------------
-- Generators
--------------------------------------------------------------------------------

genStressByte :: Gen Word8
genStressByte = Gen.frequency
  [ (45, Gen.word8 Range.constantBounded)
  , (55, Gen.element
      [ 0x00, 0x01, 0x02, 0x09, 0x0A, 0x0D, 0x1E, 0x1F
      , 0x20, 0x21, 0x22, 0x23, 0x2C, 0x5B, 0x5C, 0x5D
      , 0x7E, 0x7F, 0x80, 0x81, 0x9F, 0xA0, 0xFE, 0xFF
      ])
  ]

gen16Bytes :: Gen [Word8]
gen16Bytes = Gen.list (Range.singleton 16) genStressByte

gen64Bytes :: Gen [Word8]
gen64Bytes = Gen.list (Range.singleton 64) genStressByte

--------------------------------------------------------------------------------
-- Exhaustive checks
--------------------------------------------------------------------------------

vec16ExhaustiveTests :: TestTree
vec16ExhaustiveTests = testGroup "Exhaustive Checks (+simd)"
  [ testCase "simdAvailable is True" $
      assertBool "simdAvailable" simdAvailable
  , testCase "bitMask16# exact lanes" $
      assertEqual "bitMask16#"
        [0x01,0x02,0x04,0x08,0x10,0x20,0x40,0x80, 0x01,0x02,0x04,0x08,0x10,0x20,0x40,0x80]
        (unpackVec16 (bitMask16# (# #)))
  , testCase "splat16# and splat16W8# exhaustive over all 256 Word8 values (and upper-bit truncation)" $ do
      mapM_ (\b -> do
        let !(W# w#)   = fromIntegral b :: Word
            !(W# wHi#) = (0xDEADBEEF00 .|. fromIntegral b) :: Word
            expected   = replicate 16 b
        assertEqual ("splat16W8# " ++ show b) expected (unpackVec16 (splat16W8# b))
        assertEqual ("splat16# " ++ show b) expected (unpackVec16 (splat16# w#))
        assertEqual ("splat16# masked " ++ show b) expected (unpackVec16 (splat16# wHi#))
        ) [0 .. 255 :: Word8]
  , testCase "firstMatchIndex16# single-lane match at every lane 0..15 (incl. lo/hi 7 vs 8) & no-match" $ do
      let noneIdx = withVec16 (replicate 16 0x00) (\v -> I# (firstMatchIndex16# v))
      assertEqual "no match -> 16" 16 noneIdx
      mapM_ (\lane -> do
        let maskBytes = [if i == lane then 0xFF else 0x00 | i <- [0 .. 15 :: Int]]
            actual    = withVec16 maskBytes (\v -> I# (firstMatchIndex16# v))
        assertEqual ("lane " ++ show lane) lane actual
        ) [0 .. 15 :: Int]
  , testCase "matchCtrl16# exhaustive over all 256 byte values (16 blocks of 16)" $ do
      mapM_ (\blk -> do
        let bs = [fromIntegral (blk * 16 + i) :: Word8 | i <- [0 .. 15]]
            actual = withVec16 bs (\v -> unpackVec16 (matchCtrl16# (splat16# 1##) v))
            expected = [if b <= 0x1F then 0xFF else 0x00 | b <- bs]
        assertEqual ("block " ++ show blk) expected actual
        ) [0 .. 15 :: Int]
  , testCase "anyHighBit4x16# single high-bit byte at every position 0..63" $ do
      mapM_ (\pos -> do
        let bs = [if i == pos then 0x80 else 0x41 | i <- [0 .. 63 :: Int]]
            actual =
              withVec16 (take 16 bs) $ \c0 ->
              withVec16 (take 16 (drop 16 bs)) $ \c1 ->
              withVec16 (take 16 (drop 32 bs)) $ \c2 ->
              withVec16 (take 16 (drop 48 bs)) $ \c3 ->
                W64# (anyHighBit4x16# c0 c1 c2 c3) /= 0
        assertEqual ("pos " ++ show pos) True actual
        ) [0 .. 63 :: Int]
  ]

--------------------------------------------------------------------------------
-- Properties
--------------------------------------------------------------------------------

prop_zeroToMask16_oracle :: Property
prop_zeroToMask16_oracle = withTests 1000 $ property $ do
  bs <- forAll gen16Bytes
  let actual = withVec16 bs (\v -> unpackVec16 (zeroToMask16# (splat16# 1##) v))
  actual === [if b == 0 then 0xFF else 0x00 | b <- bs]

prop_eqVec16_and_eqByte16_oracle :: Property
prop_eqVec16_and_eqByte16_oracle = withTests 1000 $ property $ do
  bs     <- forAll gen16Bytes
  target <- forAll genStressByte
  let !(W# tW#) = fromIntegral target :: Word
      actualVec  = withVec16 bs (\v -> unpackVec16 (eqVec16# (splat16# 1##) (splat16W8# target) v))
      actualByte = withVec16 bs (\v -> unpackVec16 (eqByte16# (splat16# 1##) tW# v))
      expected   = [if b == target then 0xFF else 0x00 | b <- bs]
  actualVec === expected
  actualByte === expected

prop_pairOr_oracle :: Property
prop_pairOr_oracle = withTests 1000 $ property $ do
  as <- forAll gen16Bytes
  bs <- forAll gen16Bytes
  let actual = withVec16 as (\va -> withVec16 bs (\vb -> unpackVec16 (pairOr# va vb)))
      pairFold xs = [xs !! (2 * k) .|. xs !! (2 * k + 1) | k <- [0 .. 7]]
      expected = pairFold as ++ pairFold bs
  actual === expected

prop_movemask64_single_pair_and_swar_agreement :: Property
prop_movemask64_single_pair_and_swar_agreement = withTests 1000 $ property $ do
  bs   <- forAll gen64Bytes
  tgtA <- forAll genStressByte
  tgtB <- forAll genStressByte
  let (maskPairA, maskPairB, maskSingleA, maskSingleB) =
        withVec16 (take 16 bs) $ \c0 ->
        withVec16 (take 16 (drop 16 bs)) $ \c1 ->
        withVec16 (take 16 (drop 32 bs)) $ \c2 ->
        withVec16 (take 16 (drop 48 bs)) $ \c3 ->
          let !vOne = splat16# 1##
              !vBM  = bitMask16# (# #)
              !vA   = splat16W8# tgtA
              !vB   = splat16W8# tgtB
              !qA   = reduce4to16# vBM (eqVec16# vOne vA c0) (eqVec16# vOne vA c1)
                                       (eqVec16# vOne vA c2) (eqVec16# vOne vA c3)
              !qB   = reduce4to16# vBM (eqVec16# vOne vB c0) (eqVec16# vOne vB c1)
                                       (eqVec16# vOne vB c2) (eqVec16# vOne vB c3)
              !(# pA, pB #) = finishPairMasks# qA qB
              !sA = finishSingleMask# qA
              !sB = finishSingleMask# qB
          in (W64# pA, W64# pB, W64# sA, W64# sB)
      expA = oracleMask64 (map (== tgtA) bs)
      expB = oracleMask64 (map (== tgtB) bs)
      -- Also cross-check against SWAR combine8# for differential verification!
      ws = [pack8Bytes (take 8 (drop (k * 8) bs)) | k <- [0 .. 7]]
      swarA = case ws of
        [w0,w1,w2,w3,w4,w5,w6,w7] ->
          let !sp = splat64W8# tgtA
          in W64# (combine8# (eqByte8# (w64# w0) sp) (eqByte8# (w64# w1) sp)
                             (eqByte8# (w64# w2) sp) (eqByte8# (w64# w3) sp)
                             (eqByte8# (w64# w4) sp) (eqByte8# (w64# w5) sp)
                             (eqByte8# (w64# w6) sp) (eqByte8# (w64# w7) sp))
        _ -> error "impossible"
  maskPairA   === expA
  maskPairB   === expB
  maskSingleA === expA
  maskSingleB === expB
  maskPairA   === swarA

prop_anyHighBit4x16_oracle :: Property
prop_anyHighBit4x16_oracle = withTests 1000 $ property $ do
  bs <- forAll $ Gen.frequency
    [ (45, Gen.list (Range.singleton 64) (Gen.word8 (Range.linear 0x00 0x7F)))
    , (55, gen64Bytes)
    ]
  let actual =
        withVec16 (take 16 bs) $ \c0 ->
        withVec16 (take 16 (drop 16 bs)) $ \c1 ->
        withVec16 (take 16 (drop 32 bs)) $ \c2 ->
        withVec16 (take 16 (drop 48 bs)) $ \c3 ->
          W64# (anyHighBit4x16# c0 c1 c2 c3) /= 0
  actual === any (>= 0x80) bs

prop_unpack_any_firstMatchIndex16_oracle :: Property
prop_unpack_any_firstMatchIndex16_oracle = withTests 1000 $ property $ do
  bs     <- forAll gen16Bytes
  target <- forAll genStressByte
  let (lo, hi, anyM, firstIdx) =
        withVec16 bs $ \v ->
          let !maskV = eqVec16# (splat16# 1##) (splat16W8# target) v
              !(# lo#, hi# #) = unpackMask16# maskV
          in (W64# lo#, W64# hi#, anyMatch16# maskV, I# (firstMatchIndex16# maskV))
      maskBytes = [if b == target then 0xFF else 0x00 | b <- bs]
      expLo     = pack8Bytes (take 8 maskBytes)
      expHi     = pack8Bytes (drop 8 maskBytes)
      expAny    = any (== target) bs
      expFirst  = fromMaybe 16 (findIndex (== target) bs)
  lo       === expLo
  hi       === expHi
  anyM     === expAny
  firstIdx === expFirst

vec16OracleTests :: TestTree
vec16OracleTests = testGroup "Vec16 (128-bit Word8X16# SIMD primitives vs byte-by-byte oracle)"
  [ vec16ExhaustiveTests
  , testProperty "zeroToMask16# vs byte-by-byte oracle"                prop_zeroToMask16_oracle
  , testProperty "eqVec16# & eqByte16# vs byte-by-byte oracle"         prop_eqVec16_and_eqByte16_oracle
  , testProperty "pairOr# vs pairwise adjacent OR oracle"              prop_pairOr_oracle
  , testProperty "reduce4to16# + finish{Pair,Single}Mask# vs oracle & SWAR" prop_movemask64_single_pair_and_swar_agreement
  , testProperty "anyHighBit4x16# vs any (>= 0x80) oracle"             prop_anyHighBit4x16_oracle
  , testProperty "unpackMask16# / anyMatch16# / firstMatchIndex16#"    prop_unpack_any_firstMatchIndex16_oracle
  ]
