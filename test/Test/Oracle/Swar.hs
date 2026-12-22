{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE MagicHash #-}

-- | Readable byte-by-byte reference oracles for every primitive in
-- "Data.Talos.Simd.Swar" ('splat64#', 'splat64W8#', 'hasZero8#', 'eqByte8#',
-- 'matchCtrl8#', 'packMSB8#', 'combine8#', 'anyHighBit8x8#',
-- 'firstMatchIndex8#').
module Test.Oracle.Swar
  ( swarOracleTests
  ) where

import Data.Bits (setBit, shiftL, shiftR, testBit, (.&.), (.|.))
import Data.List (findIndex)
import Data.Maybe (fromMaybe)
import Data.Talos.Simd.BitLogic (w64#)
import Data.Talos.Simd.Swar
  ( anyHighBit8x8#
  , combine8#
  , eqByte8#
  , firstMatchIndex8#
  , hasZero8#
  , matchCtrl8#
  , packMSB8#
  , splat64#
  , splat64W8#
  )
import GHC.Exts (Int(..), Word(..), or64#)
import GHC.Word (Word64(..), Word8(..))
import Hedgehog (Gen, Property, forAll, property, withTests, (===))
import qualified Hedgehog.Gen as Gen
import qualified Hedgehog.Range as Range
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (assertEqual, testCase)
import Test.Tasty.Hedgehog (testProperty)

--------------------------------------------------------------------------------
-- Little-endian byte packing helpers & readable oracles
--------------------------------------------------------------------------------

pack8Bytes :: [Word8] -> Word64
pack8Bytes bs =
  foldl (\acc (i, b) -> acc .|. shiftL (fromIntegral b) (i * 8)) 0 (zip [0 .. 7] bs)

unpack8Bytes :: Word64 -> [Word8]
unpack8Bytes w = [fromIntegral (shiftR w (i * 8) .&. 0xFF) | i <- [0 .. 7]]

oraclePredicate8 :: (Word8 -> Bool) -> [Word8] -> Word64
oraclePredicate8 p bs =
  pack8Bytes [if p b then 0x80 else 0x00 | b <- bs]

oracleCombine64 :: [Bool] -> Word64
oracleCombine64 flags =
  foldl (\acc (i, f) -> if f then setBit acc i else acc) 0 (zip [0 .. 63] flags)

--------------------------------------------------------------------------------
-- Stress generators (heavy on SWAR borrow/carry-hazard bytes!)
--------------------------------------------------------------------------------

-- | Biased toward SWAR borrow/carry-hazard adjacent bytes:
-- 0x00/0x01, 0x1F/0x20, 0x22/0x23 ("#hashtag"), 0x5B/0x5C/0x5D, 0x7F/0x80, 0xFE/0xFF.
genHazardByte :: Gen Word8
genHazardByte = Gen.frequency
  [ (45, Gen.word8 Range.constantBounded)
  , (55, Gen.element
      [ 0x00, 0x01, 0x02, 0x09, 0x0A, 0x0D, 0x1E, 0x1F
      , 0x20, 0x21, 0x22, 0x23, 0x2C, 0x5B, 0x5C, 0x5D
      , 0x7E, 0x7F, 0x80, 0x81, 0x9F, 0xA0, 0xFE, 0xFF
      ])
  ]

gen8Bytes :: Gen [Word8]
gen8Bytes = Gen.list (Range.singleton 8) genHazardByte

gen64Bytes :: Gen [Word8]
gen64Bytes = Gen.list (Range.singleton 64) genHazardByte

--------------------------------------------------------------------------------
-- Exhaustive unit tests & Hedgehog properties
--------------------------------------------------------------------------------

swarExhaustiveTests :: TestTree
swarExhaustiveTests = testGroup "Exhaustive Checks"
  [ testCase "splat64W8# and splat64# across all 256 Word8 values (and upper-bit masking)" $ do
      mapM_ (\b -> do
        let expected = pack8Bytes (replicate 8 b)
            !(W# w#) = fromIntegral b :: Word
            !(W# wHi#) = (0xDEADBEEF00 .|. fromIntegral b) :: Word
        assertEqual ("splat64W8# " ++ show b) expected (W64# (splat64W8# b))
        assertEqual ("splat64# " ++ show b) expected (W64# (splat64# w#))
        assertEqual ("splat64# masked " ++ show b) expected (W64# (splat64# wHi#))
        ) [0 .. 255 :: Word8]
  , testCase "matchCtrl8# exhaustive over all 256 byte values (32 chunks of 8)" $ do
      mapM_ (\blk -> do
        let bs = [fromIntegral (blk * 8 + i) :: Word8 | i <- [0 .. 7]]
            w  = pack8Bytes bs
        assertEqual ("blk " ++ show blk) (oraclePredicate8 (<= 0x1F) bs) (W64# (matchCtrl8# (w64# w)))
        ) [0 .. 31 :: Int]
  , testCase "packMSB8# exhaustive over all 256 byte-MSB masks" $ do
      mapM_ (\bits -> do
        let flags  = [testBit bits i | i <- [0 .. 7]]
            swarM  = pack8Bytes [if f then 0x80 else 0x00 | f <- flags]
            actual = W64# (packMSB8# (w64# swarM))
        assertEqual ("bits " ++ show bits) (fromIntegral bits :: Word64) actual
        ) [0 .. 255 :: Int]
  , testCase "eqByte8# carry-hazard regression (\"#hashtag\", (0x00, 0x01))" $ do
      let hashtag = pack8Bytes [0x22, 0x23, 0x68, 0x61, 0x73, 0x68, 0x74, 0x61] -- "\"#hashta"
          qtMask  = W64# (eqByte8# (w64# hashtag) (splat64W8# 0x22))
      assertEqual "only lane 0 matches quote" (oraclePredicate8 (== 0x22) (unpack8Bytes hashtag)) qtMask
      let zeroOne = pack8Bytes [0x01, 0x00, 0x01, 0x00, 0x80, 0x7F, 0xFF, 0x00]
          zMask   = W64# (hasZero8# (w64# zeroOne))
      assertEqual "exact zero lanes" (oraclePredicate8 (== 0x00) (unpack8Bytes zeroOne)) zMask
  , testCase "anyHighBit8x8# all-0x7F returns 0 and single high-bit byte at every position 0..63" $ do
      let w7f = w64# 0x7F7F7F7F7F7F7F7F
      assertEqual "all 0x7F" 0 (W64# (anyHighBit8x8# w7f w7f w7f w7f w7f w7f w7f w7f))
      mapM_ (\pos -> do
        let bytes = [if i == pos then 0x80 else 0x7F | i <- [0 .. 63 :: Int]]
            ws    = [pack8Bytes (take 8 (drop (k * 8) bytes)) | k <- [0 .. 7]]
        case ws of
          [w0,w1,w2,w3,w4,w5,w6,w7] ->
            let res = W64# (anyHighBit8x8# (w64# w0) (w64# w1) (w64# w2) (w64# w3)
                                           (w64# w4) (w64# w5) (w64# w6) (w64# w7))
            in assertEqual ("pos " ++ show pos) True (res /= 0)
          _ -> error "impossible"
        ) [0 .. 63 :: Int]
  ]

prop_hasZero8_oracle :: Property
prop_hasZero8_oracle = withTests 1000 $ property $ do
  bs <- forAll gen8Bytes
  let w = pack8Bytes bs
  W64# (hasZero8# (w64# w)) === oraclePredicate8 (== 0) bs

prop_eqByte8_oracle :: Property
prop_eqByte8_oracle = withTests 1000 $ property $ do
  bs     <- forAll gen8Bytes
  target <- forAll genHazardByte
  let w = pack8Bytes bs
  W64# (eqByte8# (w64# w) (splat64W8# target)) === oraclePredicate8 (== target) bs

prop_matchCtrl8_oracle :: Property
prop_matchCtrl8_oracle = withTests 1000 $ property $ do
  bs <- forAll gen8Bytes
  let w = pack8Bytes bs
  W64# (matchCtrl8# (w64# w)) === oraclePredicate8 (<= 0x1F) bs

prop_combine8_oracle :: Property
prop_combine8_oracle = withTests 1000 $ property $ do
  bs     <- forAll gen64Bytes
  target <- forAll genHazardByte
  let chunks = [pack8Bytes (take 8 (drop (k * 8) bs)) | k <- [0 .. 7]]
      cSplat = splat64W8# target
  case chunks of
    [w0,w1,w2,w3,w4,w5,w6,w7] -> do
      let actual = W64# (combine8#
            (eqByte8# (w64# w0) cSplat) (eqByte8# (w64# w1) cSplat)
            (eqByte8# (w64# w2) cSplat) (eqByte8# (w64# w3) cSplat)
            (eqByte8# (w64# w4) cSplat) (eqByte8# (w64# w5) cSplat)
            (eqByte8# (w64# w6) cSplat) (eqByte8# (w64# w7) cSplat))
      actual === oracleCombine64 (map (== target) bs)
    _ -> error "impossible"

prop_anyHighBit8x8_oracle :: Property
prop_anyHighBit8x8_oracle = withTests 1000 $ property $ do
  bs <- forAll $ Gen.frequency
    [ (45, Gen.list (Range.singleton 64) (Gen.word8 (Range.linear 0x00 0x7F))) -- pure ASCII
    , (55, gen64Bytes)
    ]
  let chunks = [pack8Bytes (take 8 (drop (k * 8) bs)) | k <- [0 .. 7]]
  case chunks of
    [w0,w1,w2,w3,w4,w5,w6,w7] -> do
      let actual = W64# (anyHighBit8x8# (w64# w0) (w64# w1) (w64# w2) (w64# w3)
                                        (w64# w4) (w64# w5) (w64# w6) (w64# w7)) /= 0
      actual === any (>= 0x80) bs
    _ -> error "impossible"

prop_firstMatchIndex8_oracle :: Property
prop_firstMatchIndex8_oracle = withTests 1000 $ property $ do
  bs   <- forAll gen8Bytes
  tgtA <- forAll genHazardByte
  tgtB <- forAll genHazardByte
  let w      = pack8Bytes bs
      maskA# = eqByte8# (w64# w) (splat64W8# tgtA)
      maskB# = eqByte8# (w64# w) (splat64W8# tgtB)
      maskOR = or64# maskA# maskB#
  I# (firstMatchIndex8# maskA#) === fromMaybe 8 (findIndex (== tgtA) bs)
  I# (firstMatchIndex8# maskOR) === fromMaybe 8 (findIndex (\b -> b == tgtA || b == tgtB) bs)

swarOracleTests :: TestTree
swarOracleTests = testGroup "SWAR (64-bit borrow-free primitives vs byte-by-byte oracle)"
  [ swarExhaustiveTests
  , testProperty "hasZero8# vs byte-by-byte oracle"        prop_hasZero8_oracle
  , testProperty "eqByte8# vs byte-by-byte oracle"         prop_eqByte8_oracle
  , testProperty "matchCtrl8# vs (<= 0x1F) oracle"         prop_matchCtrl8_oracle
  , testProperty "combine8# vs 64-byte bitmask oracle"     prop_combine8_oracle
  , testProperty "anyHighBit8x8# vs any (>= 0x80) oracle"  prop_anyHighBit8x8_oracle
  , testProperty "firstMatchIndex8# vs findIndex oracle"   prop_firstMatchIndex8_oracle
  ]
