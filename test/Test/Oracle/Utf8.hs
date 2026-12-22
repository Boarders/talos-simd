{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE UnboxedTuples #-}

-- | Readable [RFC 3629](https://datatracker.ietf.org/doc/html/rfc3629) UTF-8
-- reference oracles for "Data.Talos.Simd.Utf8" ('stepUtf8#',
-- 'validateUtf8Block#', 'validateUtf8Block64#', 'validateUtf8Range#',
-- 'validateUtf8BS', 'writeUtf8#').
module Test.Oracle.Utf8
  ( oracleValidateUtf8Bytes
  , oracleFirstInvalidUtf8Offset
  , oracleEncodeUtf8Codepoint
  , utf8OracleTests
  ) where

import Data.Bits (shiftR, (.&.), (.|.))
import qualified Data.ByteString as BS
import Data.Talos.Simd.Buffer (PaddedBuffer(..), fromByteString)
import Data.Talos.Simd.Utf8
  ( stepUtf8#
  , validateUtf8BS
  , validateUtf8Block#
  , validateUtf8Block64#
  , validateUtf8Range#
  , writeUtf8#
  )
import GHC.Exts
  ( Int(..)
  , indexWord8Array#
  , newByteArray#
  , unsafeFreezeByteArray#
  , writeWord8Array#
  )
import GHC.IO (IO(..), unsafePerformIO)
import GHC.Word (Word8(..))
import Hedgehog (Gen, Property, forAll, property, withTests, (===))
import qualified Hedgehog.Gen as Gen
import qualified Hedgehog.Range as Range
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (assertEqual, testCase)
import Test.Tasty.Hedgehog (testProperty)

--------------------------------------------------------------------------------
-- Readable RFC 3629 Section 4 reference oracles
--------------------------------------------------------------------------------

-- | Readable RFC 3629 UTF-8 validator over a byte list.
oracleValidateUtf8Bytes :: [Word8] -> Bool
oracleValidateUtf8Bytes bs = oracleFirstInvalidUtf8Offset bs == Nothing

-- | Readable RFC 3629 UTF-8 validator returning the 0-based byte offset of the
-- first invalid byte (or @length bs - 1@ on a truncated trailing multi-byte
-- sequence), matching 'validateUtf8Range#' exactly.
oracleFirstInvalidUtf8Offset :: [Word8] -> Maybe Int
oracleFirstInvalidUtf8Offset = go 0
  where
    isCont b = b >= 0x80 && b <= 0xBF

    go !_ [] = Nothing
    go !i (b0 : rest)
      | b0 <= 0x7F = go (i + 1) rest
      | b0 >= 0xC2 && b0 <= 0xDF =
          case rest of
            []             -> Just i
            (b1 : r)
              | isCont b1  -> go (i + 2) r
              | otherwise  -> Just (i + 1)
      | b0 == 0xE0 =
          case rest of
            []                                -> Just i
            (b1 : _) | b1 < 0xA0 || b1 > 0xBF -> Just (i + 1)
            [_]                               -> Just (i + 1)
            (_ : b2 : r)
              | isCont b2                     -> go (i + 3) r
              | otherwise                     -> Just (i + 2)
      | (b0 >= 0xE1 && b0 <= 0xEC) || (b0 >= 0xEE && b0 <= 0xEF) =
          case rest of
            []                     -> Just i
            (b1 : _) | not (isCont b1) -> Just (i + 1)
            [_]                    -> Just (i + 1)
            (_ : b2 : r)
              | isCont b2          -> go (i + 3) r
              | otherwise          -> Just (i + 2)
      | b0 == 0xED =
          case rest of
            []                                -> Just i
            (b1 : _) | b1 < 0x80 || b1 > 0x9F -> Just (i + 1)
            [_]                               -> Just (i + 1)
            (_ : b2 : r)
              | isCont b2                     -> go (i + 3) r
              | otherwise                     -> Just (i + 2)
      | b0 == 0xF0 =
          case rest of
            []                                -> Just i
            (b1 : _) | b1 < 0x90 || b1 > 0xBF -> Just (i + 1)
            [_]                               -> Just (i + 1)
            (_ : b2 : _) | not (isCont b2)    -> Just (i + 2)
            [_, _]                            -> Just (i + 2)
            (_ : _ : b3 : r)
              | isCont b3                     -> go (i + 4) r
              | otherwise                     -> Just (i + 3)
      | b0 >= 0xF1 && b0 <= 0xF3 =
          case rest of
            []                         -> Just i
            (b1 : _) | not (isCont b1) -> Just (i + 1)
            [_]                        -> Just (i + 1)
            (_ : b2 : _) | not (isCont b2) -> Just (i + 2)
            [_, _]                     -> Just (i + 2)
            (_ : _ : b3 : r)
              | isCont b3              -> go (i + 4) r
              | otherwise              -> Just (i + 3)
      | b0 == 0xF4 =
          case rest of
            []                                -> Just i
            (b1 : _) | b1 < 0x80 || b1 > 0x8F -> Just (i + 1)
            [_]                               -> Just (i + 1)
            (_ : b2 : _) | not (isCont b2)    -> Just (i + 2)
            [_, _]                            -> Just (i + 2)
            (_ : _ : b3 : r)
              | isCont b3                     -> go (i + 4) r
              | otherwise                     -> Just (i + 3)
      | otherwise = Just i

-- | Readable RFC 3629 codepoint -> UTF-8 byte sequence encoder.
oracleEncodeUtf8Codepoint :: Int -> [Word8]
oracleEncodeUtf8Codepoint cp
  | cp < 0x80    = [fromIntegral cp]
  | cp < 0x800   = [ fromIntegral (0xC0 .|. shiftR cp 6)
                   , fromIntegral (0x80 .|. (cp .&. 0x3F))
                   ]
  | cp < 0x10000 = [ fromIntegral (0xE0 .|. shiftR cp 12)
                   , fromIntegral (0x80 .|. (shiftR cp 6 .&. 0x3F))
                   , fromIntegral (0x80 .|. (cp .&. 0x3F))
                   ]
  | otherwise    = [ fromIntegral (0xF0 .|. shiftR cp 18)
                   , fromIntegral (0x80 .|. (shiftR cp 12 .&. 0x3F))
                   , fromIntegral (0x80 .|. (shiftR cp 6 .&. 0x3F))
                   , fromIntegral (0x80 .|. (cp .&. 0x3F))
                   ]

--------------------------------------------------------------------------------
-- Fast wrappers
--------------------------------------------------------------------------------

runValidateUtf8Blocks64 :: BS.ByteString -> Bool
runValidateUtf8Blocks64 bs =
  let !(PaddedBuffer ba _ padded) = fromByteString bs
      go off st
        | off >= padded = st == 0
        | otherwise =
            let !(I# off#) = off
                !(I# st#)  = st
                !st'#      = validateUtf8Block64# ba off# st#
            in go (off + 64) (I# st'#)
  in go 0 0

runValidateUtf8Chunked :: BS.ByteString -> [Int] -> Bool
runValidateUtf8Chunked bs cuts =
  let !(PaddedBuffer ba len _) = fromByteString bs
      go off [] st =
        let !(I# o#) = off
            !(I# e#) = len
            !(I# s#) = st
        in I# (validateUtf8Block# ba o# e# s#) == 0
      go off (c : cs) st =
        let end = min len (off + c)
            !(I# o#) = off
            !(I# e#) = end
            !(I# s#) = st
            !st' = I# (validateUtf8Block# ba o# e# s#)
        in go end cs st'
  in go 0 cuts 0

runValidateUtf8Range :: BS.ByteString -> Int -> Int -> Maybe Int
runValidateUtf8Range bs (I# start#) (I# end#) =
  let !(PaddedBuffer ba _ _) = fromByteString bs
      !r# = validateUtf8Range# ba start# end#
  in if I# r# < 0 then Nothing else Just (I# r#)

runWriteUtf8At :: Int -> Int -> ([Word8], [Word8], [Word8])
runWriteUtf8At preOff (I# cp#) = unsafePerformIO $ IO $ \s0 ->
  let bufSize = preOff + 8
      !(I# bufSize#) = bufSize
      !(I# preOff#)  = preOff
  in case newByteArray# bufSize# s0 of
       (# s1, mba #) ->
         let fill i s
               | i >= bufSize = s
               | otherwise =
                   let !(I# i#) = i
                       !(W8# sent#) = fromIntegral (0xA0 + (i `mod` 16))
                   in fill (i + 1) (writeWord8Array# mba i# sent# s)
             !s2 = fill 0 s1
         in case writeUtf8# mba preOff# cp# s2 of
              (# s3, endOff# #) ->
                case unsafeFreezeByteArray# mba s3 of
                  (# s4, ba #) ->
                    let preBytes  = [W8# (indexWord8Array# ba i#) | I# i# <- [0 .. preOff - 1]]
                        written   = [W8# (indexWord8Array# ba i#) | I# i# <- [preOff .. I# endOff# - 1]]
                        tailBytes = [W8# (indexWord8Array# ba i#) | I# i# <- [I# endOff# .. bufSize - 1]]
                    in (# s4, (preBytes, written, tailBytes) #)

runWriteUtf8 :: Int -> [Word8]
runWriteUtf8 cp = let (_, w, _) = runWriteUtf8At 0 cp in w

-- | Readable RFC 3629 DFA state transition oracle over all 9 DFA states
-- (@0@ accept, @1..7@ continuation states, @12@ reject) and all 256 byte values.
oracleStepUtf8 :: Int -> Int -> Int
oracleStepUtf8 st b = case st of
  0  -- accept (start of codepoint)
    | b <= 0x7F               -> 0
    | b >= 0xC2 && b <= 0xDF  -> 1  -- need 1 cont (80..BF)
    | b == 0xE0               -> 4  -- need A0..BF then 1 cont
    | (b >= 0xE1 && b <= 0xEC) || (b >= 0xEE && b <= 0xEF) -> 2 -- need 2 cont
    | b == 0xED               -> 5  -- need 80..9F then 1 cont
    | b == 0xF0               -> 6  -- need 90..BF then 2 cont
    | b >= 0xF1 && b <= 0xF3  -> 3  -- need 3 cont
    | b == 0xF4               -> 7  -- need 80..8F then 2 cont
    | otherwise               -> 12
  1  -> if b >= 0x80 && b <= 0xBF then 0  else 12
  2  -> if b >= 0x80 && b <= 0xBF then 1  else 12
  3  -> if b >= 0x80 && b <= 0xBF then 2  else 12
  4  -> if b >= 0xA0 && b <= 0xBF then 1  else 12
  5  -> if b >= 0x80 && b <= 0x9F then 1  else 12
  6  -> if b >= 0x90 && b <= 0xBF then 2  else 12
  7  -> if b >= 0x80 && b <= 0x8F then 2  else 12
  _  -> 12 -- reject (absorbing)

--------------------------------------------------------------------------------
-- Generators
--------------------------------------------------------------------------------

genUtf8StressBytes :: Gen BS.ByteString
genUtf8StressBytes = Gen.frequency
  [ (30, Gen.bytes (Range.linear 0 200))
  , (35, do
      -- Pure valid UTF-8 with rich mix of 1/2/3/4-byte codepoints & 64B boundary crossings
      cps <- Gen.list (Range.linear 0 80) genValidScalar
      pure (BS.pack (concatMap oracleEncodeUtf8Codepoint cps)))
  , (35, do
      -- Mix valid multi-byte sequences with every RFC 3629 invalid class
      chunks <- Gen.list (Range.linear 0 40) $ Gen.frequency
        [ (30, BS.singleton <$> Gen.word8 (Range.linear 0x00 0x7F))
        , (15, BS.pack <$> sequence [Gen.word8 (Range.linear 0xC2 0xDF), Gen.word8 (Range.linear 0x80 0xBF)])
        , (15, Gen.element
            [ BS.pack [0xE0, 0xA0, 0x80]
            , BS.pack [0xED, 0x9F, 0xBF]
            , BS.pack [0xEE, 0x80, 0x80]
            , BS.pack [0xF0, 0x90, 0x80, 0x80]
            , BS.pack [0xF4, 0x8F, 0xBF, 0xBF]
            ])
        , (40, Gen.element
            [ BS.pack [0x80]
            , BS.pack [0xBF]
            , BS.pack [0xC0, 0x80]
            , BS.pack [0xC0, 0xAF]
            , BS.pack [0xC1, 0xBF]
            , BS.pack [0xC2]
            , BS.pack [0xE0, 0x9F, 0xBF]
            , BS.pack [0xED, 0xA0, 0x80]
            , BS.pack [0xED, 0xBF, 0xBF]
            , BS.pack [0xF0, 0x8F, 0xBF, 0xBF]
            , BS.pack [0xF4, 0x90, 0x80, 0x80]
            , BS.pack [0xF5, 0x80, 0x80, 0x80]
            , BS.pack [0xFE]
            , BS.pack [0xFF]
            , BS.pack [0xE2, 0x82]
            , BS.pack [0xF0, 0x9F, 0x98]
            ])
        ]
      pure (BS.concat chunks))
  ]

genValidScalar :: Gen Int
genValidScalar = Gen.frequency
  [ (30, Gen.int (Range.linear 0x0000 0x007F))
  , (25, Gen.int (Range.linear 0x0080 0x07FF))
  , (20, Gen.int (Range.linear 0x0800 0xD7FF))
  , (10, Gen.int (Range.linear 0xE000 0xFFFF))
  , (15, Gen.int (Range.linear 0x10000 0x10FFFF))
  ]

--------------------------------------------------------------------------------
-- Properties & exhaustive checks
--------------------------------------------------------------------------------

prop_validateUtf8Block64_oracle :: Property
prop_validateUtf8Block64_oracle = withTests 1000 $ property $ do
  bs <- forAll genUtf8StressBytes
  runValidateUtf8Blocks64 bs === oracleValidateUtf8Bytes (BS.unpack bs)

prop_validateUtf8Block_arbitraryCuts :: Property
prop_validateUtf8Block_arbitraryCuts = withTests 1000 $ property $ do
  bs   <- forAll genUtf8StressBytes
  cuts <- forAll (Gen.list (Range.linear 0 12) (Gen.int (Range.linear 0 32)))
  runValidateUtf8Chunked bs cuts === oracleValidateUtf8Bytes (BS.unpack bs)

prop_validateUtf8Range_exactOffset :: Property
prop_validateUtf8Range_exactOffset = withTests 1000 $ property $ do
  bs    <- forAll genUtf8StressBytes
  start <- forAll (Gen.int (Range.linear 0 (BS.length bs)))
  end   <- forAll (Gen.int (Range.linear start (BS.length bs)))
  let slice = BS.take (end - start) (BS.drop start bs)
      expected = (+ start) <$> oracleFirstInvalidUtf8Offset (BS.unpack slice)
  runValidateUtf8Range bs start end === expected

prop_validateUtf8BS_oracle :: Property
prop_validateUtf8BS_oracle = withTests 1000 $ property $ do
  bs <- forAll genUtf8StressBytes
  validateUtf8BS bs === oracleValidateUtf8Bytes (BS.unpack bs)

prop_validateUtf8BS_asciiFastPathBoundaries :: Property
prop_validateUtf8BS_asciiFastPathBoundaries = withTests 600 $ property $ do
  preLen  <- forAll (Gen.int (Range.linear 0 40))
  postLen <- forAll (Gen.int (Range.linear 0 40))
  mid     <- forAll genUtf8StressBytes
  let bs = BS.replicate preLen 0x61 <> mid <> BS.replicate postLen 0x62
  validateUtf8BS bs === oracleValidateUtf8Bytes (BS.unpack bs)

prop_writeUtf8_oracle :: Property
prop_writeUtf8_oracle = withTests 1000 $ property $ do
  cp     <- forAll genValidScalar
  preOff <- forAll (Gen.int (Range.linear 0 16))
  let (pre, encoded, tailB) = runWriteUtf8At preOff cp
      expectedPre  = [fromIntegral (0xA0 + (i `mod` 16)) | i <- [0 .. preOff - 1]]
      expectedTail = [fromIntegral (0xA0 + (i `mod` 16)) | i <- [preOff + length encoded .. preOff + 7]]
  pre     === expectedPre
  encoded === oracleEncodeUtf8Codepoint cp
  tailB   === expectedTail
  validateUtf8BS (BS.pack encoded) === True

-- | Exhaustively verify all 9x256 'stepUtf8#' transitions, 64B-boundary split/truncated
-- sequences, 'validateUtf8Range#' edges, and boundary codepoints for 'writeUtf8#'.
utf8ExhaustiveTests :: TestTree
utf8ExhaustiveTests = testGroup "Exhaustive Boundary Checks"
  [ testCase "stepUtf8# exact across all 9 DFA states x 256 bytes (2,304 transitions)" $ do
      let states = [0, 1, 2, 3, 4, 5, 6, 7, 12 :: Int]
      mapM_ (\st ->
        mapM_ (\b -> do
          let !(I# st#) = st
              !(I# b#)  = b
          assertEqual ("state=" ++ show st ++ " byte=" ++ show b)
            (oracleStepUtf8 st b) (I# (stepUtf8# st# b#))
          ) [0 .. 255 :: Int]
        ) states
  , testCase "64B-boundary split and truncated multi-byte sequences" $ do
      -- Valid 4-byte emoji (F0 9F 98 80) starting at offsets 61, 62, 63
      mapM_ (\off -> do
        let bs = BS.replicate off 0x61 <> BS.pack [0xF0, 0x9F, 0x98, 0x80] <> BS.replicate 8 0x62
        assertEqual ("valid 4B at off=" ++ show off) True (runValidateUtf8Blocks64 bs)
        assertEqual ("valid 4B range at off=" ++ show off) Nothing (runValidateUtf8Range bs 0 (BS.length bs))
        assertEqual ("valid 4B BS at off=" ++ show off) True (validateUtf8BS bs)
        ) [61, 62, 63]
      -- Exact 64-byte input ending in truncated multi-byte sequence (1, 2, 3 bytes of 4B char)
      mapM_ (\trunc -> do
        let bs = BS.replicate (64 - length trunc) 0x61 <> BS.pack trunc
        assertEqual ("truncated 64B block64 " ++ show trunc) False (runValidateUtf8Blocks64 bs)
        assertEqual ("truncated 64B range " ++ show trunc) (Just 63) (runValidateUtf8Range bs 0 64)
        assertEqual ("truncated 64B BS " ++ show trunc) False (validateUtf8BS bs)
        ) [[0xC2], [0xE2, 0x82], [0xF0, 0x9F, 0x98]]
      -- Incomplete sequence ending block 0 followed by all-ASCII block 1
      let badSpan = BS.replicate 63 0x61 <> BS.pack [0xC2] <> BS.replicate 64 0x62
      assertEqual "incomplete blk0 + ASCII blk1 (block64)" False (runValidateUtf8Blocks64 badSpan)
      assertEqual "incomplete blk0 + ASCII blk1 (range)"   (Just 64) (runValidateUtf8Range badSpan 0 (BS.length badSpan))
      assertEqual "incomplete blk0 + ASCII blk1 (BS)"      False (validateUtf8BS badSpan)
  , testCase "validateUtf8Range# empty, inverted, truncated, and SWAR ASCII-fast-path transitions" $ do
      let bs = BS.replicate 20 0x61 <> BS.pack [0xC3, 0xA9, 0xF0, 0x9F, 0x98, 0x80] <> BS.replicate 16 0x62
      assertEqual "start == end" Nothing (runValidateUtf8Range bs 5 5)
      assertEqual "start > end"  Nothing (runValidateUtf8Range bs 10 5)
      assertEqual "full valid range" Nothing (runValidateUtf8Range bs 0 (BS.length bs))
      -- Truncated right inside 2-byte char at offset 20 (end = 21)
      assertEqual "truncated 2B at end=21" (Just 20) (runValidateUtf8Range bs 0 21)
      -- Truncated inside 4-byte emoji at offset 22..25 (end = 25)
      assertEqual "truncated 4B at end=25" (Just 24) (runValidateUtf8Range bs 0 25)
      -- Non-zero start crossing SWAR 8-byte ASCII fast-path into invalid byte
      let bad = BS.replicate 19 0x61 <> BS.pack [0xC0, 0xAF] <> BS.replicate 10 0x62
      assertEqual "SWAR fast-path -> invalid at 19" (Just 19) (runValidateUtf8Range bad 3 (BS.length bad))
  , testCase "writeUtf8# exact RFC 3629 boundary codepoints" $ do
      let boundaries = [0x00, 0x7F, 0x80, 0x7FF, 0x800, 0xD7FF, 0xE000, 0xFFFF, 0x10000, 0x10FFFF]
      mapM_ (\cp -> assertEqual ("U+" ++ show cp) (oracleEncodeUtf8Codepoint cp) (runWriteUtf8 cp)) boundaries
  ]

utf8OracleTests :: TestTree
utf8OracleTests = testGroup "UTF-8 (RFC 3629 DFA & encoder vs byte-list oracle)"
  [ utf8ExhaustiveTests
  , testProperty "validateUtf8Block64# vs RFC 3629 oracle"                prop_validateUtf8Block64_oracle
  , testProperty "validateUtf8Block# arbitrary chunk cuts vs oracle"      prop_validateUtf8Block_arbitraryCuts
  , testProperty "validateUtf8Range# exact first-error offset vs oracle"  prop_validateUtf8Range_exactOffset
  , testProperty "validateUtf8BS (8B SWAR fast-path) vs oracle"           prop_validateUtf8BS_oracle
  , testProperty "validateUtf8BS ASCII/non-ASCII mod-8 boundaries"        prop_validateUtf8BS_asciiFastPathBoundaries
  , testProperty "writeUtf8# vs mathematical RFC 3629 encoder"            prop_writeUtf8_oracle
  ]
