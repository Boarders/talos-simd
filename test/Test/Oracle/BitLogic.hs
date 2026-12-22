{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE UnboxedTuples #-}

-- | Readable bit-by-bit reference oracles for every primitive in
-- "Data.Talos.Simd.BitLogic".
module Test.Oracle.BitLogic
  ( oracleValidBlockMask
  , oraclePrefixXor
  , oracleEscapeStep
  , oraclePopCount
  , oracleBitIndexes
  , bitLogicOracleTests
  ) where

import Data.Bits (bit, popCount, setBit, testBit, (.|.))
import Data.Talos.Simd.BitLogic
  ( escapeStep#
  , fastPopCnt64#
  , prefixXor#
  , validBlockMask#
  , w64#
  , writeBitIndexes#
  )
import GHC.Exts
  ( Int(..)
  , newByteArray#
  , readWord32Array#
  , writeWord32Array#
  )
import GHC.IO (IO(..), unsafePerformIO)
import GHC.Word (Word32(..), Word64(..))
import Hedgehog (Gen, Property, forAll, property, withTests, (===))
import qualified Hedgehog.Gen as Gen
import qualified Hedgehog.Range as Range
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (assertEqual, testCase)
import Test.Tasty.Hedgehog (testProperty)

--------------------------------------------------------------------------------
-- Readable reference oracles
--------------------------------------------------------------------------------

-- | Bit @i@ (@0..63@) is 1 iff @byteOff + i < rawLen@.
oracleValidBlockMask :: Int -> Int -> Word64
oracleValidBlockMask byteOff rawLen =
  foldl (\acc i -> if byteOff + i < rawLen then setBit acc i else acc) 0 [0 .. 63]

-- | Bit @i@ of the result is the XOR of bits @0..i@ of @w@.
oraclePrefixXor :: Word64 -> Word64
oraclePrefixXor w = go 0 False 0
  where
    go !i !acc !out
      | i >= 64   = out
      | otherwise =
          let acc' = acc /= testBit w i
              out' = if acc' then setBit out i else out
          in go (i + 1) acc' out'

-- | Left-to-right backslash escape scanner for one 64-byte block.
oracleEscapeStep :: Word64 -> Bool -> (Word64, Bool)
oracleEscapeStep bsMask prevIsEscaped = go 0 prevIsEscaped 0
  where
    go !i !isEsc !out
      | i >= 64   = (out, isEsc)
      | otherwise =
          let out'        = if isEsc then setBit out i else out
              isBackslash = testBit bsMask i
              nextIsEsc   = isBackslash && not isEsc
          in go (i + 1) nextIsEsc out'

-- | Count how many bits in @0..63@ are set.
oraclePopCount :: Word64 -> Int
oraclePopCount w = length [i | i <- [0 .. 63], testBit w i]

-- | Ascending list of @base + i@ for every set bit @i@ in @0..63@.
oracleBitIndexes :: Word32 -> Word64 -> [Word32]
oracleBitIndexes base w = [base + fromIntegral i | i <- [0 .. 63], testBit w i]

--------------------------------------------------------------------------------
-- Fast wrappers
--------------------------------------------------------------------------------

runValidBlockMask :: Int -> Int -> Word64
runValidBlockMask (I# off#) (I# rawLen#) = W64# (validBlockMask# off# rawLen#)

runPrefixXor :: Word64 -> Word64
runPrefixXor w = W64# (prefixXor# (w64# w))

runEscapeStep :: Word64 -> Bool -> (Word64, Bool)
runEscapeStep bs prevEsc =
  let !prevW = if prevEsc then 1 else 0
      !(# esc#, next# #) = escapeStep# (w64# bs) (w64# prevW)
  in (W64# esc#, W64# next# /= 0)

runPopCount :: Word64 -> Int
runPopCount w = I# (fastPopCnt64# (w64# w))

-- | Run 'writeBitIndexes#' with all 128 Word32 slots pre-filled with sentinels,
-- returning @(prefixVals, writtenVals, untouchedTailVals)@ where @untouchedTailVals@
-- are all slots at or beyond the documented speculative-write upper bound
-- @preCount + (if w == 0 then 0 else max 4 (popCount w))@.
runWriteBitIndexesAtIO :: Int -> Word32 -> Word64 -> IO ([Word32], [Word32], [Word32])
runWriteBitIndexesAtIO preCount (W32# base#) w = IO $ \s0 ->
  let totalSlots = 128 :: Int
      specLimit  = preCount + (if w == 0 then 0 else max 4 (popCount w))
  in case newByteArray# 512# s0 of
       (# s1, mba #) ->
         let fillAll i s
               | i >= totalSlots = s
               | otherwise =
                   let !(I# i#) = i
                       !(W32# sent#) = 0xDEADBEEF + fromIntegral i
                   in fillAll (i + 1) (writeWord32Array# mba i# sent# s)
             !s2 = fillAll 0 s1
             !(I# pre#) = preCount
         in case writeBitIndexes# mba pre# base# (w64# w) s2 of
              (# s3, endIdx# #) ->
                let readRange i stop s
                      | i < stop =
                          let !(I# i#) = i
                          in case readWord32Array# mba i# s of
                               (# s', v# #) ->
                                 case readRange (i + 1) stop s' of
                                   (# s'', rest #) -> (# s'', W32# v# : rest #)
                      | otherwise = (# s, [] #)
                in case readRange 0 preCount s3 of
                     (# s4, prefixVals #) ->
                       case readRange preCount (I# endIdx#) s4 of
                         (# s5, writtenVals #) ->
                           case readRange specLimit totalSlots s5 of
                             (# s6, tailVals #) -> (# s6, (prefixVals, writtenVals, tailVals) #)

--------------------------------------------------------------------------------
-- Generators
--------------------------------------------------------------------------------

genInterestingMask :: Gen Word64
genInterestingMask = Gen.frequency
  [ (35, Gen.word64 Range.constantBounded)
  , (15, Gen.element
      [ 0
      , 0xFFFFFFFFFFFFFFFF
      , 1
      , bit 63
      , 1 .|. bit 63
      , 0x5555555555555555
      , 0xAAAAAAAAAAAAAAAA
      , 0x00000000FFFFFFFF
      , 0xFFFFFFFF00000000
      , 0x7FFFFFFFFFFFFFFF
      , 0xFFFFFFFFFFFFFFFE
      ])
  , (25, do
      start <- Gen.int (Range.linear 0 63)
      len   <- Gen.int (Range.linear 1 (64 - start))
      pure (foldl setBit 0 [start .. start + len - 1]))
  , (25, do
      k    <- Gen.int (Range.linear 1 6)
      idxs <- Gen.list (Range.singleton k) (Gen.int (Range.linear 0 63))
      pure (foldl setBit 0 idxs))
  ]

--------------------------------------------------------------------------------
-- Properties
--------------------------------------------------------------------------------

prop_validBlockMask_oracle :: Property
prop_validBlockMask_oracle = withTests 1000 $ property $ do
  byteOff <- forAll (Gen.frequency
    [ (40, (* 64) <$> Gen.int (Range.linear 0 20))
    , (60, Gen.int (Range.linear 0 1000))
    ])
  remDelta <- forAll (Gen.frequency
    [ (50, Gen.int (Range.linear (-10) 80))
    , (30, Gen.element [-1, 0, 1, 2, 31, 32, 62, 63, 64, 65])
    , (20, Gen.int (Range.linear 0 500))
    ])
  let rawLen = max 0 (byteOff + remDelta)
  runValidBlockMask byteOff rawLen === oracleValidBlockMask byteOff rawLen

prop_prefixXor_oracle :: Property
prop_prefixXor_oracle = withTests 1000 $ property $ do
  w <- forAll genInterestingMask
  runPrefixXor w === oraclePrefixXor w

prop_escapeStep_oracle :: Property
prop_escapeStep_oracle = withTests 1000 $ property $ do
  bs      <- forAll genInterestingMask
  prevEsc <- forAll Gen.bool
  runEscapeStep bs prevEsc === oracleEscapeStep bs prevEsc

prop_escapeStep_multiblock_oracle :: Property
prop_escapeStep_multiblock_oracle = withTests 500 $ property $ do
  blocks <- forAll (Gen.list (Range.linear 1 8) genInterestingMask)
  let stepFast (acc, prev) bs =
        let (esc, next) = runEscapeStep bs prev
        in (acc ++ [esc], next)
      stepRef (acc, prev) bs =
        let (esc, next) = oracleEscapeStep bs prev
        in (acc ++ [esc], next)
  foldl stepFast ([], False) blocks === foldl stepRef ([], False) blocks

prop_fastPopCnt64_oracle :: Property
prop_fastPopCnt64_oracle = withTests 1000 $ property $ do
  w <- forAll genInterestingMask
  runPopCount w === oraclePopCount w

prop_writeBitIndexes_oracle :: Property
prop_writeBitIndexes_oracle = withTests 1000 $ property $ do
  w        <- forAll genInterestingMask
  base     <- forAll (Gen.word32 (Range.linear 0 1000000))
  preCount <- forAll (Gen.int (Range.linear 0 16))
  let specLimit = preCount + (if w == 0 then 0 else max 4 (popCount w))
      (prefixVals, actual, tailVals) = unsafePerformIO (runWriteBitIndexesAtIO preCount base w)
      expectedPrefix = [0xDEADBEEF + fromIntegral i | i <- [0 .. preCount - 1]]
      expectedTail   = [0xDEADBEEF + fromIntegral i | i <- [specLimit .. 127]]
  prefixVals === expectedPrefix
  actual     === oracleBitIndexes base w
  tailVals   === expectedTail

writeBitIndexesBoundaryTests :: TestTree
writeBitIndexesBoundaryTests = testCase "writeBitIndexes# exact popcnt boundaries (0,1,2,3,4,5,64) & speculative-write bound" $ do
  let cases =
        [ ("popcnt=0 (0 writes)", 0 :: Word64)
        , ("popcnt=1 (bit 0)",    bit 0)
        , ("popcnt=1 (bit 63)",   bit 63)
        , ("popcnt=2",            bit 0 .|. bit 63)
        , ("popcnt=3",            bit 0 .|. bit 31 .|. bit 63)
        , ("popcnt=4",            bit 0 .|. bit 1 .|. bit 62 .|. bit 63)
        , ("popcnt=5 (slow loop)", bit 0 .|. bit 1 .|. bit 2 .|. bit 3 .|. bit 63)
        , ("popcnt=64 (all bits)", 0xFFFFFFFFFFFFFFFF)
        ]
  mapM_ (\(lbl, w) -> do
    let preCount  = 5
        specLimit = preCount + (if w == 0 then 0 else max 4 (popCount w))
    (pre, actual, tailV) <- runWriteBitIndexesAtIO preCount 1024 w
    assertEqual (lbl ++ " prefix") [0xDEADBEEF + fromIntegral i | i <- [0 .. preCount - 1]] pre
    assertEqual (lbl ++ " values") (oracleBitIndexes 1024 w) actual
    assertEqual (lbl ++ " untouched tail") [0xDEADBEEF + fromIntegral i | i <- [specLimit .. 127]] tailV
    ) cases

bitLogicOracleTests :: TestTree
bitLogicOracleTests = testGroup "BitLogic (fast bit-parallel vs readable bit-by-bit)"
  [ writeBitIndexesBoundaryTests
  , testProperty "validBlockMask# vs bit-range oracle"          prop_validBlockMask_oracle
  , testProperty "prefixXor# vs bit-by-bit oracle"              prop_prefixXor_oracle
  , testProperty "escapeStep# vs left-to-right oracle"          prop_escapeStep_oracle
  , testProperty "escapeStep# multi-block carry vs oracle"      prop_escapeStep_multiblock_oracle
  , testProperty "fastPopCnt64# vs bit-counting oracle"         prop_fastPopCnt64_oracle
  , testProperty "writeBitIndexes# vs ascending set-bit list"   prop_writeBitIndexes_oracle
  ]
