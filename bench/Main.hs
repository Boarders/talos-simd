{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE UnboxedSums #-}
{-# LANGUAGE UnboxedTuples #-}

-- | Head-to-head microbenchmark suite for @talos-simd@ primitives vs scalar
-- and standard-library baselines.
--
-- Writes reproducible CSV results to @bench/results.csv@ (consumed by
-- @bench/plot_benchmarks.R@ to generate @docs/benchmarks.png@).
--
-- Every workload:
--   * verifies exact equality between fast implementations and baselines before timing,
--   * reads inputs through an 'IORef' per iteration (blocking GHC full-laziness / CSE),
--   * forces results to normal form ('rnf'), and
--   * reports the best of 5 runs.
module Main where

import Bench.Vec16 (benchFirstMatchVec16, benchScanVec16, benchUtf8Vec16)
import Control.DeepSeq (NFData(..), force)
import Control.Exception (evaluate)
import Control.Monad (when)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Builder as BSB
import qualified Data.ByteString.Char8 as BS8
import qualified Data.ByteString.Lazy as LBS
import Data.IORef (newIORef, readIORef)
import Data.Int (Int64)
import Data.Ratio ((%))
import Data.Talos.Simd
import Foreign.Marshal.Alloc (allocaBytes)
import Foreign.Ptr (minusPtr)
import GHC.Clock (getMonotonicTimeNSec)
import GHC.Exts
import GHC.Float (castDoubleToWord64)
import GHC.IO (IO(..))
import GHC.Word (Word64(..), Word8(..))
import System.Directory (createDirectoryIfMissing)
import System.Exit (exitFailure)
import Text.Printf (printf)

--------------------------------------------------------------------------------
-- Honest timing helpers (best of 5 runs, IORef input read, full NFData forcing)
--------------------------------------------------------------------------------

{-# NOINLINE benchThroughput #-}
benchThroughput :: NFData b => String -> Int -> Int -> a -> (a -> IO b) -> IO Double
benchThroughput label byteLen iters input act = do
  ref <- newIORef input
  _ <- evaluate . force =<< (act =<< readIORef ref)
  _ <- evaluate . force =<< (act =<< readIORef ref)
  let runOnce = do
        t0 <- getMonotonicTimeNSec
        let loop 0 = pure ()
            loop !k = do
              !x <- readIORef ref
              !v <- act x
              _ <- evaluate (rnf v)
              loop (k - 1)
        loop iters
        t1 <- getMonotonicTimeNSec
        pure (fromIntegral (t1 - t0) / 1e9 :: Double)
  best <- minimum <$> sequence [runOnce, runOnce, runOnce, runOnce, runOnce]
  let mbps = (fromIntegral byteLen * fromIntegral iters) / (best * 1e6)
      ms   = (best / fromIntegral iters) * 1000.0
  printf "  %-46s %8.1f MB/s  (%6.3f ms)\n" label mbps ms
  pure mbps

{-# NOINLINE benchOps #-}
benchOps :: NFData b => String -> Int -> Int -> a -> (a -> IO b) -> IO Double
benchOps label opsPerIter iters input act = do
  ref <- newIORef input
  _ <- evaluate . force =<< (act =<< readIORef ref)
  _ <- evaluate . force =<< (act =<< readIORef ref)
  let runOnce = do
        t0 <- getMonotonicTimeNSec
        let loop 0 = pure ()
            loop !k = do
              !x <- readIORef ref
              !v <- act x
              _ <- evaluate (rnf v)
              loop (k - 1)
        loop iters
        t1 <- getMonotonicTimeNSec
        pure (fromIntegral (t1 - t0) / 1e9 :: Double)
  best <- minimum <$> sequence [runOnce, runOnce, runOnce, runOnce, runOnce]
  let totalOps = fromIntegral opsPerIter * fromIntegral iters :: Double
      mops     = totalOps / (best * 1e6)
      nsPerOp  = (best * 1e9) / totalOps
  printf "  %-46s %7.2f Mops/s (%6.2f ns/op)\n" label mops nsPerOp
  pure mops

--------------------------------------------------------------------------------
-- 1. 64-byte Classify + Movemask kernels (Scalar vs SWAR vs Vec16)
--------------------------------------------------------------------------------

{-# NOINLINE benchScanScalar #-}
benchScanScalar :: Word8 -> Word8 -> PaddedBuffer -> Word64
benchScanScalar (W8# bA#) (W8# bB#) (PaddedBuffer ba _ (I# paddedLen#)) =
  let !iA# = word2Int# (word8ToWord# bA#)
      !iB# = word2Int# (word8ToWord# bB#)
      goBlock off acc
        | isTrue# (off >=# paddedLen#) = W64# acc
        | otherwise =
            let !(# mA, mB, hi #) = scan64 off 0# (w64# 0) (w64# 0) (w64# 0)
            in goBlock (off +# 64#) (xor64# acc (xor64# mA (xor64# mB hi)))
      scan64 base i mA mB hi
        | isTrue# (i >=# 64#) = (# mA, mB, hi #)
        | otherwise =
            let !b   = word2Int# (word8ToWord# (indexWord8Array# ba (base +# i)))
                !bitI = uncheckedShiftL64# (w64# 1) i
                !mA' = if isTrue# (b ==# iA#) then or64# mA bitI else mA
                !mB' = if isTrue# (b ==# iB#) then or64# mB bitI else mB
                !hi' = if isTrue# (b >=# 0x80#) then or64# hi (w64# 1) else hi
            in scan64 base (i +# 1#) mA' mB' hi'
  in goBlock 0# (w64# 0)

{-# NOINLINE benchScanSwar #-}
benchScanSwar :: Word8 -> Word8 -> PaddedBuffer -> Word64
benchScanSwar bA bB (PaddedBuffer ba _ (I# paddedLen#)) =
  let !spA = splat64W8# bA
      !spB = splat64W8# bB
      go off acc
        | isTrue# (off >=# paddedLen#) = W64# acc
        | otherwise =
            let !wo = uncheckedIShiftRL# off 3#
                !w0 = indexWord64Array# ba wo
                !w1 = indexWord64Array# ba (wo +# 1#)
                !w2 = indexWord64Array# ba (wo +# 2#)
                !w3 = indexWord64Array# ba (wo +# 3#)
                !w4 = indexWord64Array# ba (wo +# 4#)
                !w5 = indexWord64Array# ba (wo +# 5#)
                !w6 = indexWord64Array# ba (wo +# 6#)
                !w7 = indexWord64Array# ba (wo +# 7#)
                !mA = combine8#
                        (eqByte8# w0 spA) (eqByte8# w1 spA) (eqByte8# w2 spA) (eqByte8# w3 spA)
                        (eqByte8# w4 spA) (eqByte8# w5 spA) (eqByte8# w6 spA) (eqByte8# w7 spA)
                !mB = combine8#
                        (eqByte8# w0 spB) (eqByte8# w1 spB) (eqByte8# w2 spB) (eqByte8# w3 spB)
                        (eqByte8# w4 spB) (eqByte8# w5 spB) (eqByte8# w6 spB) (eqByte8# w7 spB)
                !hi = anyHighBit8x8# w0 w1 w2 w3 w4 w5 w6 w7
            in go (off +# 64#) (xor64# acc (xor64# mA (xor64# mB hi)))
  in go 0# (wordToWord64# 0##)

--------------------------------------------------------------------------------
-- 2. First-Match 4-target Byte Search kernels (Scalar vs SWAR vs Vec16)
--------------------------------------------------------------------------------

{-# NOINLINE benchFirstMatchScalar #-}
benchFirstMatchScalar :: Word8 -> Word8 -> Word8 -> Word8 -> PaddedBuffer -> Int
benchFirstMatchScalar (W8# w0#) (W8# w1#) (W8# w2#) (W8# w3#) (PaddedBuffer ba (I# rawLen#) _) =
  let !i0# = word2Int# (word8ToWord# w0#)
      !i1# = word2Int# (word8ToWord# w1#)
      !i2# = word2Int# (word8ToWord# w2#)
      !i3# = word2Int# (word8ToWord# w3#)
      go p acc
        | isTrue# (p >=# rawLen#) = I# acc
        | otherwise =
            let !b = word2Int# (word8ToWord# (indexWord8Array# ba p))
                !acc' = if isTrue# (b ==# i0#) || isTrue# (b ==# i1#)
                           || isTrue# (b ==# i2#) || isTrue# (b ==# i3#)
                          then acc +# p
                          else acc
            in go (p +# 1#) acc'
  in go 0# 0#

{-# NOINLINE benchFirstMatchSwar #-}
benchFirstMatchSwar :: Word8 -> Word8 -> Word8 -> Word8 -> PaddedBuffer -> Int
benchFirstMatchSwar b0 b1 b2 b3 (PaddedBuffer ba (I# rawLen#) _) =
  let !s0 = splat64W8# b0
      !s1 = splat64W8# b1
      !s2 = splat64W8# b2
      !s3 = splat64W8# b3
      !(W8# w0#) = b0
      !(W8# w1#) = b1
      !(W8# w2#) = b2
      !(W8# w3#) = b3
      !i0# = word2Int# (word8ToWord# w0#)
      !i1# = word2Int# (word8ToWord# w1#)
      !i2# = word2Int# (word8ToWord# w2#)
      !i3# = word2Int# (word8ToWord# w3#)

      goWord p acc
        | isTrue# (p +# 8# ># rawLen#) = goTail p acc
        | otherwise =
            let !w = indexWord8ArrayAsWord64# ba p
                !m = or64# (or64# (eqByte8# w s0) (eqByte8# w s1))
                           (or64# (eqByte8# w s2) (eqByte8# w s3))
                !idx# = firstMatchIndex8# m
            in if isTrue# (idx# ==# 8#)
                 then goWord (p +# 8#) acc
                 else goWord (p +# idx# +# 1#) (acc +# p +# idx#)

      goTail p acc
        | isTrue# (p >=# rawLen#) = I# acc
        | otherwise =
            let !b = word2Int# (word8ToWord# (indexWord8Array# ba p))
                !acc' = if isTrue# (b ==# i0#) || isTrue# (b ==# i1#)
                           || isTrue# (b ==# i2#) || isTrue# (b ==# i3#)
                          then acc +# p
                          else acc
            in goTail (p +# 1#) acc'
  in goWord 0# 0#

--------------------------------------------------------------------------------
-- 3. Bit-to-Index Extraction (Scalar bit-test loop vs writeBitIndexes# RBIT+CLZ)
--------------------------------------------------------------------------------

{-# NOINLINE benchBitExtractScalar #-}
benchBitExtractScalar :: Int -> IO Int
benchBitExtractScalar (I# nBlocks#) = IO $ \s0 ->
  case newByteArray# (nBlocks# *# 64# *# 4#) s0 of
    (# s1, dst #) -> go 0# 0# (w64# 0x0104104002082080) dst s1
  where
    go blk outIdx mask dst s
      | isTrue# (blk >=# nBlocks#) = (# s, I# outIdx #)
      | otherwise =
          let !base32 = wordToWord32# (int2Word# (blk *# 64#))
          in case extractScalar dst outIdx base32 mask 0# s of
               (# s', outIdx' #) ->
                 let !mask' = xor64# (uncheckedShiftL64# mask 7#) (uncheckedShiftRL64# mask 57#)
                 in go (blk +# 1#) outIdx' mask' dst s'

    extractScalar arr idx base m bitIdx s
      | isTrue# (bitIdx >=# 64#) = (# s, idx #)
      | otherwise =
          if isTrue# (neWord64# (and64# m (uncheckedShiftL64# (w64# 1) bitIdx)) (w64# 0))
            then
              let !val# = plusWord32# base (wordToWord32# (int2Word# bitIdx))
                  !s'   = writeWord32Array# arr idx val# s
              in extractScalar arr (idx +# 1#) base m (bitIdx +# 1#) s'
            else extractScalar arr idx base m (bitIdx +# 1#) s

{-# NOINLINE benchWriteBitIndexes #-}
benchWriteBitIndexes :: Int -> IO Int
benchWriteBitIndexes (I# nBlocks#) = IO $ \s0 ->
  case newByteArray# (nBlocks# *# 64# *# 4#) s0 of
    (# s1, dst #) -> go 0# 0# (w64# 0x0104104002082080) dst s1
  where
    go blk outIdx mask dst s
      | isTrue# (blk >=# nBlocks#) = (# s, I# outIdx #)
      | otherwise =
          let !base32 = wordToWord32# (int2Word# (blk *# 64#))
          in case writeBitIndexes# dst outIdx base32 mask s of
               (# s', outIdx' #) ->
                 let !mask' = xor64# (uncheckedShiftL64# mask 7#) (uncheckedShiftRL64# mask 57#)
                 in go (blk +# 1#) outIdx' mask' dst s'

--------------------------------------------------------------------------------
-- 4. UTF-8 Validation Scalar DFA baseline
--------------------------------------------------------------------------------

{-# NOINLINE benchUtf8Scalar #-}
benchUtf8Scalar :: PaddedBuffer -> Bool
benchUtf8Scalar (PaddedBuffer ba (I# rawLen#) _) =
  isTrue# (validateUtf8Block# ba 0# rawLen# Utf8Accept# ==# Utf8Accept#)

--------------------------------------------------------------------------------
-- 5. Eisel-Lemire vs exact Rational Double parsing
--------------------------------------------------------------------------------

data DecSpec = DecSpec
  { dsMant :: {-# UNPACK #-} !Word64
  , dsExp  :: {-# UNPACK #-} !Int
  , dsNeg  :: !Bool
  }

instance NFData DecSpec where
  rnf (DecSpec !_ !_ !_) = ()

{-# NOINLINE benchParseDoubleRational #-}
benchParseDoubleRational :: [DecSpec] -> Word64
benchParseDoubleRational = go 0
  where
    go !acc [] = acc
    go !acc (DecSpec m e neg : rest) =
      let !r  = (toInteger m % 1) * ((10 :: Rational) ^^ e)
          !d0 = fromRational r :: Double
          !d  = if neg then negate d0 else d0
      in go (acc `xorW64` castDoubleToWord64 d) rest

{-# NOINLINE benchParseDoubleEL #-}
benchParseDoubleEL :: [DecSpec] -> Word64
benchParseDoubleEL = go (w64# 0)
  where
    go acc [] = W64# acc
    go acc (DecSpec (W64# m#) (I# e#) neg : rest) =
      let !neg# = if neg then 1# else 0#
          !bits = case computeDoubleEL# m# e# neg# of
            (# _ | #)  -> w64# 0
            (# | d# #) -> castDoubleToWord64# d#
      in go (xor64# acc bits) rest

xorW64 :: Word64 -> Word64 -> Word64
xorW64 (W64# a) (W64# b) = W64# (xor64# a b)

--------------------------------------------------------------------------------
-- 6. Ryu direct Ptr Double formatting
--------------------------------------------------------------------------------

{-# NOINLINE benchRyuDirect #-}
benchRyuDirect :: [Double] -> IO Int
benchRyuDirect ds = allocaBytes 32 $ \buf -> go 0 ds buf
  where
    go !total [] _ = pure total
    go !total (d : rest) buf = do
      endPtr <- writeDoubleRyu buf d
      go (total + (endPtr `minusPtr` buf)) rest buf

--------------------------------------------------------------------------------
-- CSV output & main
--------------------------------------------------------------------------------

data CsvRow = CsvRow
  { rowPanel    :: !String
  , rowWorkload :: !String
  , rowImpl     :: !String
  , rowValue    :: !Double
  , rowUnit     :: !String
  }

formatCsvRow :: CsvRow -> String
formatCsvRow (CsvRow panel wl impl val unitStr) =
  printf "%s,\"%s\",\"%s\",%.2f,%s" panel wl impl val unitStr

main :: IO ()
main = do
  printf "talos-simd head-to-head microbenchmarks (simdAvailable=%s)\n\n" (show simdAvailable)

  -- Corpora (1 MiB)
  let !rowChunk  = BS8.pack "1048576,AAPL,NASDAQ,189.52,4200,\"normal trade payload\",2026-12-18\n"
      !asciiBS   = BS.concat (replicate ((1024 * 1024) `div` BS.length rowChunk) rowChunk)
      !asciiLen  = BS.length asciiBS
      !asciiPB   = fromByteString asciiBS
      -- Clean-run heavy corpus (~1 match per 64 bytes) for First-Match search
      !scanChunk = BS8.pack "request_id=9f8e7d6c5b4a3210 status=200 region=us-east-1 payload\n"
      !scanBS    = BS.concat (replicate ((1024 * 1024) `div` BS.length scanChunk) scanChunk)
      !scanLen   = BS.length scanBS
      !scanPB    = fromByteString scanBS
      !utf8Chunk = BS.pack
        ([0x61, 0x62, 0x63, 0x20, 0xC3, 0xA9, 0x20, 0xE6, 0x97, 0xA5, 0xE6, 0x9C, 0xAC, 0x20, 0xF0, 0x9F, 0x98, 0x80, 0x0A]
         ++ replicate 45 0x78)
      !utf8BS    = BS.concat (replicate ((1024 * 1024) `div` BS.length utf8Chunk) utf8Chunk)
      !utf8Len   = BS.length utf8BS
      !utf8PB    = fromByteString utf8BS

  ------------------------------------------------------------------------------
  -- 1. 64B Classify + Movemask (1 MiB)
  ------------------------------------------------------------------------------
  let !cScal = benchScanScalar 0x2C 0x0A asciiPB
      !cSwar = benchScanSwar   0x2C 0x0A asciiPB
  when (cScal /= cSwar) $ putStrLn "MISMATCH: Scan Scalar vs SWAR!" >> exitFailure
  when simdAvailable $ do
    let !cVec = benchScanVec16 0x2C 0x0A asciiPB
    when (cScal /= cVec) $ putStrLn "MISMATCH: Scan Scalar vs Vec16!" >> exitFailure

  printf "=== 1. 64B Classify + Movemask (%d bytes, ',' & '\\n') ===\n" asciiLen
  s1Base <- benchThroughput "Baseline (Scalar byte loop)"               asciiLen 60  asciiPB (pure . benchScanScalar 0x2C 0x0A)
  s1Swar <- benchThroughput "talos-simd (SWAR 64-bit)"                  asciiLen 250 asciiPB (pure . benchScanSwar   0x2C 0x0A)
  s1Vec  <- if simdAvailable
              then benchThroughput "talos-simd (Vec16 128-bit SIMD)"    asciiLen 400 asciiPB (pure . benchScanVec16  0x2C 0x0A)
              else pure 0
  printf "  -> Speedup vs scalar: SWAR = %.2fx | Vec16 = %.2fx\n\n" (s1Swar / s1Base) (s1Vec / s1Base)

  ------------------------------------------------------------------------------
  -- 2. First-Match 4-Target Byte Search (1 MiB)
  ------------------------------------------------------------------------------
  let !fScal = benchFirstMatchScalar 0x2C 0x22 0x0A 0x0D scanPB
      !fSwar = benchFirstMatchSwar   0x2C 0x22 0x0A 0x0D scanPB
  when (fScal /= fSwar) $ putStrLn "MISMATCH: FirstMatch Scalar vs SWAR!" >> exitFailure
  when simdAvailable $ do
    let !fVec = benchFirstMatchVec16 0x2C 0x22 0x0A 0x0D scanPB
    when (fScal /= fVec) $ putStrLn "MISMATCH: FirstMatch Scalar vs Vec16!" >> exitFailure

  printf "=== 2. First-Match 4-Target Search (%d bytes, ',' '\"' '\\n' '\\r') ===\n" scanLen
  s2Base <- benchThroughput "Baseline (Scalar byte loop)"               scanLen 60  scanPB (pure . benchFirstMatchScalar 0x2C 0x22 0x0A 0x0D)
  s2Swar <- benchThroughput "talos-simd (SWAR 64-bit)"                  scanLen 250 scanPB (pure . benchFirstMatchSwar   0x2C 0x22 0x0A 0x0D)
  s2Vec  <- if simdAvailable
              then benchThroughput "talos-simd (Vec16 128-bit SIMD)"    scanLen 400 scanPB (pure . benchFirstMatchVec16  0x2C 0x22 0x0A 0x0D)
              else pure 0
  printf "  -> Speedup vs scalar: SWAR = %.2fx | Vec16 = %.2fx\n\n" (s2Swar / s2Base) (s2Vec / s2Base)

  ------------------------------------------------------------------------------
  -- 3. Bit-to-Index Extraction (1 MiB, 8 bits/64B block)
  ------------------------------------------------------------------------------
  cntBase <- benchBitExtractScalar 16384
  cntFast <- benchWriteBitIndexes  16384
  when (cntBase /= cntFast) $ putStrLn "MISMATCH: BitExtract counts!" >> exitFailure

  printf "=== 3. Bit-to-Index Extraction (1 MiB, 8 set bits / 64B block) ===\n"
  s3Base <- benchThroughput "Baseline (Scalar bit-test loop)"           (16384 * 64) 60  (16384 :: Int) benchBitExtractScalar
  s3Fast <- benchThroughput "talos-simd (writeBitIndexes# RBIT+CLZ)"    (16384 * 64) 250 (16384 :: Int) benchWriteBitIndexes
  printf "  -> Speedup vs scalar: %.2fx\n\n" (s3Fast / s3Base)

  ------------------------------------------------------------------------------
  -- 4. RFC 3629 UTF-8 Validation (ASCII & 23% Multi-Byte UTF-8)
  ------------------------------------------------------------------------------
  when (not (benchUtf8Scalar asciiPB) || not (validateUtf8BS asciiBS)
        || (simdAvailable && not (benchUtf8Vec16 asciiPB))) $
    putStrLn "UTF-8 ASCII validation failed!" >> exitFailure
  when (not (benchUtf8Scalar utf8PB) || not (validateUtf8BS utf8BS)
        || (simdAvailable && not (benchUtf8Vec16 utf8PB))) $
    putStrLn "UTF-8 mixed validation failed!" >> exitFailure

  printf "=== 4a. RFC 3629 UTF-8 Validation — 100%% ASCII (%d bytes) ===\n" asciiLen
  s4aBase <- benchThroughput "Baseline (Scalar RFC 3629 DFA)"           asciiLen 60  asciiPB (pure . benchUtf8Scalar)
  s4aSwar <- benchThroughput "talos-simd (SWAR validateUtf8BS)"         asciiLen 400 asciiBS (pure . validateUtf8BS)
  s4aVec  <- if simdAvailable
               then benchThroughput "talos-simd (Vec16 64B fast-path)"  asciiLen 500 asciiPB (pure . benchUtf8Vec16)
               else pure 0
  printf "  -> Speedup vs scalar: SWAR = %.2fx | Vec16 = %.2fx\n\n" (s4aSwar / s4aBase) (s4aVec / s4aBase)

  printf "=== 4b. RFC 3629 UTF-8 Validation — ~23%% Multi-Byte (%d bytes) ===\n" utf8Len
  s4bBase <- benchThroughput "Baseline (Scalar RFC 3629 DFA)"           utf8Len 60  utf8PB (pure . benchUtf8Scalar)
  s4bSwar <- benchThroughput "talos-simd (SWAR validateUtf8BS)"         utf8Len 150 utf8BS (pure . validateUtf8BS)
  printf "  -> Speedup vs scalar: %.2fx\n\n" (s4bSwar / s4bBase)

  ------------------------------------------------------------------------------
  -- 5. Double Formatting (Ryu d2s vs bytestring doubleDec)
  ------------------------------------------------------------------------------
  let !doubles = force
        [ fromIntegral ((i * 37 + 13) `mod` 1000000) / 1000.0
          + if i `mod` 7 == 0 then 1.23456789012345e-12 else 0.0
        | i <- [1 .. 50000 :: Int]
        ]
      !ryuCheckOk = all (\d -> castDoubleToWord64 (read (BS8.unpack (formatDoubleRyu d))) == castDoubleToWord64 d) (take 2000 doubles)
      !ryuBldrLen = BS.length (LBS.toStrict (BSB.toLazyByteString (foldMap encodeDoubleBuilder doubles)))
  ryuPtrLen <- benchRyuDirect doubles
  when (not ryuCheckOk || ryuBldrLen /= ryuPtrLen) $
    putStrLn "MISMATCH: Ryu double formatting round-trip / length!" >> exitFailure
  printf "=== 5. Double Formatting (50,000 finite Doubles) ===\n"
  n5Base  <- benchOps "Baseline (bytestring BSB.doubleDec)"             50000 15 doubles (pure . BS.length . LBS.toStrict . BSB.toLazyByteString . foldMap BSB.doubleDec)
  n5Bldr  <- benchOps "talos-simd (encodeDoubleBuilder / Ryu)"          50000 30 doubles (pure . BS.length . LBS.toStrict . BSB.toLazyByteString . foldMap encodeDoubleBuilder)
  n5Ptr   <- benchOps "talos-simd (writeDoubleRyu direct Ptr)"          50000 40 doubles benchRyuDirect
  printf "  -> Speedup vs bytestring: Builder = %.2fx | Direct Ptr = %.2fx\n\n" (n5Bldr / n5Base) (n5Ptr / n5Base)

  ------------------------------------------------------------------------------
  -- 6. Int64 & Word64 Decimal Formatting vs bytestring
  ------------------------------------------------------------------------------
  let !ints = force
        [ fromIntegral ((i * 1000003 + 7) * (if odd i then 1 else -1)) :: Int64
        | i <- [1 .. 100000 :: Int]
        ]
      !words64 = force
        [ fromIntegral (i * 1000003 + 7) :: Word64
        | i <- [1 .. 100000 :: Int]
        ]
  when (LBS.toStrict (BSB.toLazyByteString (foldMap encodeInt64Builder ints))
        /= LBS.toStrict (BSB.toLazyByteString (foldMap BSB.int64Dec ints))) $
    putStrLn "MISMATCH: Int64 formatting!" >> exitFailure
  when (LBS.toStrict (BSB.toLazyByteString (foldMap encodeWord64Builder words64))
        /= LBS.toStrict (BSB.toLazyByteString (foldMap BSB.word64Dec words64))) $
    putStrLn "MISMATCH: Word64 formatting!" >> exitFailure

  printf "=== 6. Int64 & Word64 Decimal Formatting (100,000 values) ===\n"
  n6iBase <- benchOps "Baseline (bytestring BSB.int64Dec)"              100000 30 ints    (pure . BS.length . LBS.toStrict . BSB.toLazyByteString . foldMap BSB.int64Dec)
  n6iFast <- benchOps "talos-simd (encodeInt64Builder)"                 100000 40 ints    (pure . BS.length . LBS.toStrict . BSB.toLazyByteString . foldMap encodeInt64Builder)
  n6wBase <- benchOps "Baseline (bytestring BSB.word64Dec)"             100000 30 words64 (pure . BS.length . LBS.toStrict . BSB.toLazyByteString . foldMap BSB.word64Dec)
  n6wFast <- benchOps "talos-simd (encodeWord64Builder)"                100000 40 words64 (pure . BS.length . LBS.toStrict . BSB.toLazyByteString . foldMap encodeWord64Builder)
  printf "  -> Speedup vs bytestring: Int64 = %.2fx | Word64 = %.2fx\n\n" (n6iFast / n6iBase) (n6wFast / n6wBase)

  ------------------------------------------------------------------------------
  -- 7. Exact Double Parsing: Eisel-Lemire vs exact Rational
  ------------------------------------------------------------------------------
  let !decSpecs = force
        [ DecSpec
            (fromIntegral ((i * 2862933555777941757 + 3037000493) `mod` 999999999999999999) + 1)
            ((i `mod` 400) - 200)
            (odd i)
        | i <- [1 .. 50000 :: Int]
        ]
      !elSum  = benchParseDoubleEL decSpecs
      !ratSum = benchParseDoubleRational decSpecs
  when (elSum /= ratSum) $ do
    printf "MISMATCH: Eisel-Lemire (%x) vs Rational (%x)!\n" elSum ratSum
    exitFailure

  printf "=== 7. Exact Binary64 Parsing (50,000 18-digit decimals -> Double) ===\n"
  n7Base <- benchOps "Baseline (base exact fromRational)"               50000 5   decSpecs (pure . benchParseDoubleRational)
  n7Fast <- benchOps "talos-simd (computeDoubleEL# Eisel-Lemire)"       50000 120 decSpecs (pure . benchParseDoubleEL)
  printf "  -> Speedup vs exact Rational: %.1fx\n\n" (n7Fast / n7Base)

  ------------------------------------------------------------------------------
  -- Write bench/results.csv for ggplot2 chart generation
  ------------------------------------------------------------------------------
  let rows =
        [ CsvRow "Scan" "64B Classify + Movemask\\n2 targets: comma & LF (1 MiB)" "Baseline (Scalar / Stdlib)" s1Base "MB/s"
        , CsvRow "Scan" "64B Classify + Movemask\\n2 targets: comma & LF (1 MiB)" "talos-simd (SWAR 64-bit)"   s1Swar "MB/s"
        ]
        ++ [CsvRow "Scan" "64B Classify + Movemask\\n2 targets: comma & LF (1 MiB)" "talos-simd (Vec16 / BitLogic)" s1Vec "MB/s" | simdAvailable]
        ++
        [ CsvRow "Scan" "First-Match Byte Search\\n4 targets: comma, quote, LF, CR (1 MiB)" "Baseline (Scalar / Stdlib)" s2Base "MB/s"
        , CsvRow "Scan" "First-Match Byte Search\\n4 targets: comma, quote, LF, CR (1 MiB)" "talos-simd (SWAR 64-bit)"   s2Swar "MB/s"
        ]
        ++ [CsvRow "Scan" "First-Match Byte Search\\n4 targets: comma, quote, LF, CR (1 MiB)" "talos-simd (Vec16 / BitLogic)" s2Vec "MB/s" | simdAvailable]
        ++
        [ CsvRow "Scan" "Bit-to-Index Extraction\\n8 bits / 64B block (1 MiB)" "Baseline (Scalar / Stdlib)" s3Base "MB/s"
        , CsvRow "Scan" "Bit-to-Index Extraction\\n8 bits / 64B block (1 MiB)" "talos-simd (Vec16 / BitLogic)" s3Fast "MB/s"
        , CsvRow "Scan" "RFC 3629 UTF-8 Validation\\n100% ASCII (1 MiB)" "Baseline (Scalar / Stdlib)" s4aBase "MB/s"
        , CsvRow "Scan" "RFC 3629 UTF-8 Validation\\n100% ASCII (1 MiB)" "talos-simd (SWAR 64-bit)"   s4aSwar "MB/s"
        ]
        ++ [CsvRow "Scan" "RFC 3629 UTF-8 Validation\\n100% ASCII (1 MiB)" "talos-simd (Vec16 / BitLogic)" s4aVec "MB/s" | simdAvailable]
        ++
        [ CsvRow "Scan" "RFC 3629 UTF-8 Validation\\n~23% multi-byte UTF-8 (1 MiB)" "Baseline (Scalar / Stdlib)" s4bBase "MB/s"
        , CsvRow "Scan" "RFC 3629 UTF-8 Validation\\n~23% multi-byte UTF-8 (1 MiB)" "talos-simd (SWAR 64-bit)"   s4bSwar "MB/s"
        , CsvRow "Numeric" "Double Formatting (Ryu d2s)\\n50k finite Doubles" "Baseline (Scalar / Stdlib)" n5Base "Mops/s"
        , CsvRow "Numeric" "Double Formatting (Ryu d2s)\\n50k finite Doubles" "talos-simd (Builder)"       n5Bldr "Mops/s"
        , CsvRow "Numeric" "Double Formatting (Ryu d2s)\\n50k finite Doubles" "talos-simd (Direct Unboxed)" n5Ptr "Mops/s"
        , CsvRow "Numeric" "Int64 Formatting (2-digit)\\n100k signed Int64s" "Baseline (Scalar / Stdlib)" n6iBase "Mops/s"
        , CsvRow "Numeric" "Int64 Formatting (2-digit)\\n100k signed Int64s" "talos-simd (Builder)"       n6iFast "Mops/s"
        , CsvRow "Numeric" "Word64 Formatting (2-digit)\\n100k unsigned Word64s" "Baseline (Scalar / Stdlib)" n6wBase "Mops/s"
        , CsvRow "Numeric" "Word64 Formatting (2-digit)\\n100k unsigned Word64s" "talos-simd (Builder)"       n6wFast "Mops/s"
        , CsvRow "Numeric" "Double Parsing (Eisel-Lemire)\\n50k 18-digit decimals" "Baseline (Scalar / Stdlib)" n7Base "Mops/s"
        , CsvRow "Numeric" "Double Parsing (Eisel-Lemire)\\n50k 18-digit decimals" "talos-simd (Direct Unboxed)" n7Fast "Mops/s"
        ]
  createDirectoryIfMissing True "bench"
  writeFile "bench/results.csv" (unlines ("panel,workload,implementation,value,unit" : map formatCsvRow rows))
  putStrLn "Wrote bench/results.csv"
