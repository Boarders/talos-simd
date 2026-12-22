{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE OverloadedStrings #-}

-- | Reference oracle tests for "Data.Talos.Simd.Bytes" ('eqRawSliceAddr#',
-- 'eqRawSliceByteArray#', 'hasPrefixSliceByteArray#',
-- 'copySliceToByteString#', 'copyByteArrayBuilder#', 'encodeStaticAddr#').
module Test.Oracle.Bytes
  ( bytesOracleTests
  ) where

import qualified Data.ByteString as BS
import qualified Data.ByteString.Builder as BSB
import Data.ByteString.Builder.Extra (toLazyByteStringWith, untrimmedStrategy)
import qualified Data.ByteString.Lazy as BSL
import Data.Talos.Simd.Buffer (PaddedBuffer(..), fromByteString)
import Data.Talos.Simd.Bytes
  ( copyByteArrayBuilder#
  , copySliceToByteString#
  , encodeStaticAddr#
  , eqRawSliceAddr#
  , eqRawSliceByteArray#
  , hasPrefixSliceByteArray#
  )
import GHC.Exts (Int(..))
import Hedgehog (Property, forAll, property, withTests, (===))
import qualified Hedgehog.Gen as Gen
import qualified Hedgehog.Range as Range
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (assertEqual, testCase)
import Test.Tasty.Hedgehog (testProperty)

--------------------------------------------------------------------------------
-- Properties
--------------------------------------------------------------------------------

prop_eqRawSliceByteArray_oracle :: Property
prop_eqRawSliceByteArray_oracle = withTests 600 $ property $ do
  haystack <- forAll (Gen.bytes (Range.linear 0 150))
  off      <- forAll (Gen.int (Range.linear 0 (BS.length haystack)))
  len      <- forAll (Gen.int (Range.linear 0 (BS.length haystack - off)))
  let slice = BS.take len (BS.drop off haystack)
  needle <- forAll $ Gen.frequency
    [ (45, pure slice)
    , (35, Gen.bytes (Range.linear 0 40))
    , (20, if BS.null slice
             then Gen.bytes (Range.linear 1 4)
             else do
               idx <- Gen.int (Range.linear 0 (BS.length slice - 1))
               let (l, r) = BS.splitAt idx slice
               pure (l <> BS.singleton (BS.head r + 1) <> BS.tail r))
    ]
  let !(PaddedBuffer hBa# _ _)           = fromByteString haystack
      !(PaddedBuffer nBa# (I# nLen#) _)  = fromByteString needle
      !(I# off#) = off
      !(I# len#) = len
  eqRawSliceByteArray# hBa# off# len# nBa# nLen# === (slice == needle)

prop_hasPrefixSliceByteArray_oracle :: Property
prop_hasPrefixSliceByteArray_oracle = withTests 600 $ property $ do
  haystack <- forAll (Gen.bytes (Range.linear 0 150))
  off      <- forAll (Gen.int (Range.linear 0 (BS.length haystack)))
  len      <- forAll (Gen.int (Range.linear 0 (BS.length haystack - off)))
  let slice = BS.take len (BS.drop off haystack)
  prefix <- forAll $ Gen.frequency
    [ (45, do
        k <- Gen.int (Range.linear 0 (BS.length slice))
        pure (BS.take k slice))
    , (35, Gen.bytes (Range.linear 0 40))
    , (20, if BS.null slice
             then Gen.bytes (Range.linear 1 4)
             else do
               k <- Gen.int (Range.linear 1 (BS.length slice))
               idx <- Gen.int (Range.linear 0 (k - 1))
               let pref = BS.take k slice
                   (l, r) = BS.splitAt idx pref
               pure (l <> BS.singleton (BS.head r + 1) <> BS.tail r))
    ]
  let !(PaddedBuffer hBa# _ _)          = fromByteString haystack
      !(PaddedBuffer pBa# (I# pLen#) _) = fromByteString prefix
      !(I# off#) = off
      !(I# len#) = len
  hasPrefixSliceByteArray# hBa# off# len# pBa# pLen# === BS.isPrefixOf prefix slice

prop_copySliceAndBuilder_oracle :: Property
prop_copySliceAndBuilder_oracle = withTests 600 $ property $ do
  haystack  <- forAll (Gen.bytes (Range.linear 0 200))
  off       <- forAll (Gen.int (Range.linear 0 (BS.length haystack)))
  len       <- forAll (Gen.int (Range.linear 0 (BS.length haystack - off)))
  chunkSize <- forAll (Gen.element [1, 2, 7, 16, 32, 64, 4096])
  let !(PaddedBuffer ba# _ _) = fromByteString haystack
      !(I# off#) = off
      !(I# len#) = len
      expected = BS.take len (BS.drop off haystack)
      copied   = copySliceToByteString# ba# off# len#
      built    = BSL.toStrict $
        toLazyByteStringWith (untrimmedStrategy chunkSize chunkSize) BSL.empty
                             (copyByteArrayBuilder# ba# off# len#)
  copied === expected
  built === expected

prop_eqRawSliceAddr_oracle :: Property
prop_eqRawSliceAddr_oracle = withTests 500 $ property $ do
  prefix <- forAll (Gen.bytes (Range.linear 0 32))
  mid    <- forAll (Gen.frequency
    [ (40, pure "screen_name")
    , (20, pure "")
    , (20, pure "screen_namE")
    , (20, Gen.bytes (Range.linear 0 20))
    ])
  suffix <- forAll (Gen.bytes (Range.linear 0 32))
  let full = prefix <> mid <> suffix
      !(PaddedBuffer ba# _ _) = fromByteString full
      !(I# off#) = BS.length prefix
      !(I# len#) = BS.length mid
  eqRawSliceAddr# ba# off# len# "screen_name"# 11# === (mid == "screen_name")
  eqRawSliceAddr# ba# off# len# ""# 0#             === BS.null mid

bytesEdgeTests :: TestTree
bytesEdgeTests = testGroup "Edge Cases (zero/negative lengths, NUL/high-byte Addr#, mid-chunk Builder)"
  [ testCase "zero and negative lengths are safe on slice comparisons and copies" $ do
      let !(PaddedBuffer ba# _ _)  = fromByteString "abc"
          !(PaddedBuffer ba2# _ _) = fromByteString "abc"
      assertEqual "eqRawSliceAddr# len=0 vs 0" True  (eqRawSliceAddr# ba# 0# 0# ""# 0#)
      assertEqual "eqRawSliceAddr# len<0"      False (eqRawSliceAddr# ba# 0# (-1#) "a"# 1#)
      assertEqual "eqRawSliceAddr# both len<0" False (eqRawSliceAddr# ba# 0# (-1#) ""# (-1#))
      assertEqual "eqRawSliceByteArray# len=0" True  (eqRawSliceByteArray# ba# 0# 0# ba2# 0#)
      assertEqual "hasPrefixSliceByteArray# neg prefix" False (hasPrefixSliceByteArray# ba# 0# 3# ba2# (-1#))
      assertEqual "hasPrefixSliceByteArray# neg slice"  False (hasPrefixSliceByteArray# ba# 0# (-2#) ba2# 0#)
      assertEqual "copySliceToByteString# len<=0" BS.empty (copySliceToByteString# ba# 0# 0#)
      assertEqual "copySliceToByteString# len<0"  BS.empty (copySliceToByteString# ba# 0# (-5#))
      assertEqual "copyByteArrayBuilder# len<=0"  BS.empty
        (BSL.toStrict (toLazyByteStringWith (untrimmedStrategy 8 8) BSL.empty (copyByteArrayBuilder# ba# 0# (-3#))))
  , testCase "eqRawSliceAddr# with embedded NUL and high bytes (0x80..0xFF)" $ do
      let payload = BS.pack [0x00, 0x7F, 0x80, 0xFE, 0xFF, 0x00]
          !(PaddedBuffer ba# _ _) = fromByteString payload
      assertEqual "exact NUL+high-byte match" True
        (eqRawSliceAddr# ba# 0# 6# "\x00\x7f\x80\xfe\xff\x00"# 6#)
      assertEqual "single high-byte mismatch" False
        (eqRawSliceAddr# ba# 0# 6# "\x00\x7f\x80\xfe\xfe\x00"# 6#)
  , testCase "encodeStaticAddr# across tiny Builder chunk sizes and prefixes (bufferFull)" $ do
      mapM_ (\chunkSz ->
        mapM_ (\prefLen -> do
          let pref = BS.replicate prefLen 0x58
              run b = BSL.toStrict (toLazyByteStringWith (untrimmedStrategy chunkSz chunkSz) BSL.empty (BSB.byteString pref <> b))
          assertEqual ("empty chunk=" ++ show chunkSz ++ " pref=" ++ show prefLen)
            pref (run (encodeStaticAddr# ""# 0#))
          assertEqual ("null chunk=" ++ show chunkSz ++ " pref=" ++ show prefLen)
            (pref <> "null") (run (encodeStaticAddr# "null"# 4#))
          assertEqual ("long chunk=" ++ show chunkSz ++ " pref=" ++ show prefLen)
            (pref <> "Hello, talos-simd!") (run (encodeStaticAddr# "Hello, talos-simd!"# 18#))
          ) [0 .. min 7 chunkSz]
        ) [1, 2, 4, 8, 18, 64]
  ]

bytesOracleTests :: TestTree
bytesOracleTests = testGroup "Bytes (ByteArray# slice compare/copy & Builder)"
  [ bytesEdgeTests
  , testProperty "eqRawSliceByteArray# vs ByteString (==)"       prop_eqRawSliceByteArray_oracle
  , testProperty "hasPrefixSliceByteArray# vs BS.isPrefixOf"     prop_hasPrefixSliceByteArray_oracle
  , testProperty "copySliceToByteString# & copyByteArrayBuilder#" prop_copySliceAndBuilder_oracle
  , testProperty "eqRawSliceAddr# vs static ByteString (==)"     prop_eqRawSliceAddr_oracle
  ]
