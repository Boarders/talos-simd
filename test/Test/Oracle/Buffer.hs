{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE OverloadedStrings #-}

-- | Reference oracle tests for "Data.Talos.Simd.Buffer" ('PaddedBuffer',
-- 64-byte alignment, trailing @0x20@ padding, 'Eq', 'Show', 'NFData', UTF-8
-- 'IsString', 'toByteString', 'stripBomBS', 'fromByteString',
-- 'fromByteStringIO', 'fromByteStringStripBom', 'fromByteStringPair',
-- 'fromByteStringPairIO', 'sliceToByteString', 'readPaddedFile').
module Test.Oracle.Buffer
  ( bufferOracleTests
  ) where

import Control.DeepSeq (force, rnf)
import Control.Exception (bracket)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Builder as BSB
import qualified Data.ByteString.Lazy as LBS
import Data.String (fromString)
import Data.Talos.Simd.Buffer
  ( PaddedBuffer(..)
  , bufferLength
  , fromByteString
  , fromByteStringIO
  , fromByteStringPair
  , fromByteStringPairIO
  , fromByteStringStripBom
  , readPaddedFile
  , sliceToByteString
  , stripBomBS
  , toByteString
  )
import Foreign.Ptr (IntPtr, ptrToIntPtr)
import GHC.Exts
  ( ByteArray#
  , Int(..)
  , byteArrayContents#
  , indexWord8Array#
  , isByteArrayPinned#
  , isTrue#
  , sizeofByteArray#
  )
import GHC.IO (unsafePerformIO)
import GHC.Ptr (Ptr(..))
import GHC.Word (Word8(..))
import Hedgehog (Gen, Property, annotate, forAll, property, withTests, (===))
import qualified Hedgehog.Gen as Gen
import qualified Hedgehog.Range as Range
import System.Directory (doesFileExist, getTemporaryDirectory, removeFile)
import System.IO (hClose, openBinaryTempFile)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (assertBool, assertEqual, testCase)
import Test.Tasty.Hedgehog (testProperty)

--------------------------------------------------------------------------------
-- Buffer invariant checker
--------------------------------------------------------------------------------

readByteArrayBytes :: ByteArray# -> Int -> [Word8]
readByteArrayBytes ba n = [W8# (indexWord8Array# ba i#) | I# i# <- [0 .. n - 1]]

checkBufferInvariants :: BS.ByteString -> PaddedBuffer -> Either String ()
checkBufferInvariants expected pb@(PaddedBuffer ba len padded) = do
  let expectedLen    = BS.length expected
      expectedPadded = if expectedLen == 0 then 0 else ((expectedLen + 63) `div` 64) * 64
      minAlloc       = expectedPadded + 64
      actualAlloc    = I# (sizeofByteArray# ba)
      pinned         = isTrue# (isByteArrayPinned# ba)
      addrInt        = ptrToIntPtr (Ptr (byteArrayContents# ba)) :: IntPtr
  if len /= expectedLen || bufferLength pb /= expectedLen
    then Left ("pbLen mismatch: " ++ show (len, expectedLen))
    else pure ()
  if padded /= expectedPadded
    then Left ("pbPadded mismatch: " ++ show (padded, expectedPadded))
    else pure ()
  if not pinned
    then Left "pbBytes is not pinned!"
    else pure ()
  if addrInt `mod` 64 /= 0
    then Left ("pbBytes not 64-byte aligned: addr=" ++ show addrInt)
    else pure ()
  if actualAlloc < minAlloc
    then Left ("backing allocation too small: " ++ show (actualAlloc, minAlloc))
    else pure ()
  let allBytes = readByteArrayBytes ba actualAlloc
      payload  = take expectedLen allBytes
      slack    = drop expectedLen allBytes
  if payload /= BS.unpack expected
    then Left "payload bytes differ from input ByteString"
    else pure ()
  if any (/= 0x20) slack
    then Left "trailing slack contains non-0x20 byte"
    else pure ()

--------------------------------------------------------------------------------
-- Generators
--------------------------------------------------------------------------------

genBufferBytes :: Gen BS.ByteString
genBufferBytes = do
  len <- Gen.frequency
    [ (45, Gen.element [0, 1, 2, 3, 15, 16, 17, 63, 64, 65, 127, 128, 129, 191, 192, 193])
    , (55, Gen.int (Range.linear 0 300))
    ]
  Gen.bytes (Range.singleton len)

--------------------------------------------------------------------------------
-- Properties
--------------------------------------------------------------------------------

prop_fromByteString_invariants :: Property
prop_fromByteString_invariants = withTests 600 $ property $ do
  bs <- forAll genBufferBytes
  let pb   = fromByteString bs
      pbIO = unsafePerformIO (fromByteStringIO bs)
  case checkBufferInvariants bs pb of
    Right () -> pure ()
    Left err -> annotate err >> (False === True)
  checkBufferInvariants bs pbIO === Right ()
  toByteString pb === bs
  pb === pbIO

prop_slicedByteString_invariants :: Property
prop_slicedByteString_invariants = withTests 400 $ property $ do
  bs <- forAll genBufferBytes
  k  <- forAll (Gen.int (Range.linear 0 (BS.length bs)))
  let sliced = BS.drop k bs
      pb     = fromByteString sliced
  checkBufferInvariants sliced pb === Right ()
  toByteString pb === sliced

prop_stripBom_oracle :: Property
prop_stripBom_oracle = withTests 500 $ property $ do
  hasBom <- forAll Gen.bool
  body   <- forAll genBufferBytes
  let bom = BS.pack [0xEF, 0xBB, 0xBF]
      bs  = if hasBom then bom <> body else body
      expected = case BS.stripPrefix bom bs of
        Just rest -> rest
        Nothing   -> bs
  stripBomBS bs === expected
  let pbStrip = fromByteStringStripBom bs
      pbKeep  = fromByteString bs
  checkBufferInvariants expected pbStrip === Right ()
  checkBufferInvariants bs pbKeep === Right ()

prop_fromByteStringPair_oracle :: Property
prop_fromByteStringPair_oracle = withTests 600 $ property $ do
  a <- forAll genBufferBytes
  b <- forAll genBufferBytes
  -- Also exercise sliced ByteStrings inside pair fusion
  ka <- forAll (Gen.int (Range.linear 0 (BS.length a)))
  kb <- forAll (Gen.int (Range.linear 0 (BS.length b)))
  let a'   = BS.drop ka a
      b'   = BS.drop kb b
      pb   = fromByteStringPair a' b'
      pbIO = unsafePerformIO (fromByteStringPairIO a' b')
  checkBufferInvariants (a' <> b') pb === Right ()
  pb === pbIO

prop_eq_show_isString_oracle :: Property
prop_eq_show_isString_oracle = withTests 400 $ property $ do
  a <- forAll genBufferBytes
  b <- forAll genBufferBytes
  (fromByteString a == fromByteString b) === (a == b)
  str <- forAll (Gen.string (Range.linear 0 80) Gen.unicode)
  let pb       = fromString str :: PaddedBuffer
      expected = LBS.toStrict (BSB.toLazyByteString (BSB.stringUtf8 str))
  toByteString pb === expected
  checkBufferInvariants expected pb === Right ()
  show pb === ("fromByteString " ++ show expected)
  rnf pb === ()
  force pb === pb

prop_sliceToByteString_oracle :: Property
prop_sliceToByteString_oracle = withTests 600 $ property $ do
  bs    <- forAll genBufferBytes
  let n = BS.length bs
  start <- forAll (Gen.int (Range.linear (-10) (n + 10)))
  end   <- forAll (Gen.int (Range.linear (-10) (n + 10)))
  let pb       = fromByteString bs
      s        = max 0 start
      e        = min n end
      expected = if e <= s then BS.empty else BS.take (e - s) (BS.drop s bs)
  sliceToByteString pb start end === expected

--------------------------------------------------------------------------------
-- Deterministic edge-case & file I/O unit tests
--------------------------------------------------------------------------------

bufferEdgeTests :: TestTree
bufferEdgeTests = testGroup "Edge Cases (BOMs, empty/exact-64B, IsString UTF-8, readPaddedFile)"
  [ testCase "empty, exact 64B, exact 128B, and empty pair" $ do
      assertEqual "empty"     (Right ()) (checkBufferInvariants BS.empty (fromByteString BS.empty))
      assertEqual "exact 64"  (Right ()) (checkBufferInvariants (BS.replicate 64 0x41) (fromByteString (BS.replicate 64 0x41)))
      assertEqual "exact 128" (Right ()) (checkBufferInvariants (BS.replicate 128 0x42) (fromByteString (BS.replicate 128 0x42)))
      assertEqual "empty pair" (Right ()) (checkBufferInvariants BS.empty (fromByteStringPair BS.empty BS.empty))
  , testCase "BOM-only, partial BOMs, double BOMs, UTF-16 BOMs" $ do
      let bom = BS.pack [0xEF, 0xBB, 0xBF]
      assertEqual "BOM-only stripped" BS.empty (stripBomBS bom)
      assertEqual "partial 1B" (BS.pack [0xEF]) (stripBomBS (BS.pack [0xEF]))
      assertEqual "partial 2B" (BS.pack [0xEF, 0xBB]) (stripBomBS (BS.pack [0xEF, 0xBB]))
      assertEqual "wrong 3rd byte" (BS.pack [0xEF, 0xBB, 0xBE]) (stripBomBS (BS.pack [0xEF, 0xBB, 0xBE]))
      assertEqual "wrong 1st byte" (BS.pack [0xEE, 0xBB, 0xBF]) (stripBomBS (BS.pack [0xEE, 0xBB, 0xBF]))
      assertEqual "double BOM strips once" bom (stripBomBS (bom <> bom))
      assertEqual "UTF-16 LE BOM preserved" (BS.pack [0xFF, 0xFE, 0x41]) (stripBomBS (BS.pack [0xFF, 0xFE, 0x41]))
      assertEqual "UTF-16 BE BOM preserved" (BS.pack [0xFE, 0xFF, 0x41]) (stripBomBS (BS.pack [0xFE, 0xFF, 0x41]))
  , testCase "IsString encodes multi-byte UTF-8 faithfully" $ do
      let pb = "Königsberg — すべての概念はKan拡張である" :: PaddedBuffer
          expected = LBS.toStrict (BSB.toLazyByteString (BSB.stringUtf8 "Königsberg — すべての概念はKan拡張である"))
      assertEqual "UTF-8 bytes" expected (toByteString pb)
      assertBool "not truncated to Latin-1" (bufferLength pb > length ("Königsberg — すべての概念はKan拡張である" :: String))
  , testCase "readPaddedFile empty & non-empty with bracket cleanup" $ do
      tmpDir <- getTemporaryDirectory
      let withTempFile content action =
            bracket
              (do (path, h) <- openBinaryTempFile tmpDir "talos-simd-buf-.bin"
                  hClose h
                  BS.writeFile path content
                  pure path)
              (\path -> do
                  exists <- doesFileExist path
                  if exists then removeFile path else pure ())
              action
      withTempFile BS.empty $ \path -> do
        pb <- readPaddedFile path
        assertEqual "empty file invariants" (Right ()) (checkBufferInvariants BS.empty pb)
      let payload = BS.pack ([0 .. 255] ++ replicate 13 0x41)
      withTempFile payload $ \path -> do
        pb <- readPaddedFile path
        assertEqual "non-empty file invariants" (Right ()) (checkBufferInvariants payload pb)
  ]

bufferOracleTests :: TestTree
bufferOracleTests = testGroup "Buffer (alignment, padding, BOM, pair fusion, slicing)"
  [ bufferEdgeTests
  , testProperty "fromByteString & fromByteStringIO invariants + toByteString" prop_fromByteString_invariants
  , testProperty "sliced ByteString (unaligned ForeignPtr) invariants"         prop_slicedByteString_invariants
  , testProperty "stripBomBS / fromByteStringStripBom / fromByteString"        prop_stripBom_oracle
  , testProperty "fromByteStringPair & IO == fromByteString (a <> b)"          prop_fromByteStringPair_oracle
  , testProperty "Eq, Show, NFData & UTF-8 IsString instances"                 prop_eq_show_isString_oracle
  , testProperty "sliceToByteString vs clamped ByteString slice"               prop_sliceToByteString_oracle
  ]
