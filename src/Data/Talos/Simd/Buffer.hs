{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE UnboxedTuples #-}

-- | Memory-layout boundary for SIMD structural scanners and On-Demand parsers.
--
-- A @PaddedBuffer@ stores immutable bytes in a 64-byte-aligned pinned
-- 'ByteArray#' padded with ASCII spaces (@0x20@) up to a multiple of 64 bytes
-- plus 64 bytes of trailing slack. This means we have the following invariants:
--
-- 1. SIMD structural scanners can unconditionally load 64-byte
--    (@4 x 128-bit@) chunks with no bounds check.
--
-- 2. When a token scanner reads past the end of a token within a block, it hits
--    an ASCII space sentinel (@0x20@) instead of an out-of-bounds read.
--
-- === Inputs we use throughout the docstring examples:
--
-- >>> let hallway = "Ash Tree Lane: five-and-a-half-minute hallway" :: BS.ByteString
-- >>> let bomNote = "\xEF\xBB\xBFZampano" :: BS.ByteString
module Data.Talos.Simd.Buffer
  ( PaddedBuffer(..)
  , bufferLength
  , toByteString
  , stripBomBS
  , fromByteString
  , fromByteStringStripBom
  , fromByteStringIO
  , fromByteStringPair
  , fromByteStringPairIO
  , readPaddedFile
  , sliceToByteString
  ) where

import Control.DeepSeq (NFData(..))
import Control.Exception (IOException, catch)
import Data.Bits (complement, (.&.))
import qualified Data.ByteString as BS
import qualified Data.ByteString.Builder as BSB
import qualified Data.ByteString.Internal as BSI
import qualified Data.ByteString.Lazy as LBS
import Data.Talos.Simd.Bytes (copySliceToByteString#)
import Foreign.ForeignPtr (withForeignPtr)
import Foreign.Ptr (plusPtr)
import GHC.Exts
import GHC.IO (IO(..), unsafeDupablePerformIO)
import System.IO (IOMode(..), hFileSize, hGetBuf, withBinaryFile)

-- $setup
-- >>> :set -XOverloadedStrings
-- >>> import qualified Data.ByteString as BS
-- >>> import Data.Talos.Simd.Buffer

-- | Immutable, 64-byte-aligned, ASCII-space-padded byte buffer.
--
-- Invariants:
--
-- * 'pbBytes' is 64-byte aligned and pinned, with \(\mathrm{pbPadded} + 64\)
--   allocated bytes (at least \(64\) bytes even when empty).
-- * Bytes in \([0, \mathrm{pbLen})\) match the original input byte-for-byte.
-- * Bytes in \([\mathrm{pbLen}, \mathrm{pbPadded} + 64)\) are filled with
--   @0x20@ (ASCII space).
-- * \(\mathrm{pbPadded} = 0\) when \(\mathrm{pbLen} = 0\), and
--   \(\lceil \mathrm{pbLen} / 64 \rceil \cdot 64\) otherwise.
data PaddedBuffer = PaddedBuffer
  { pbBytes  :: !ByteArray#           -- ^ 64-byte-aligned pinned backing byte array.
  , pbLen    :: {-# UNPACK #-} !Int   -- ^ Exact unpadded byte length of the input.
  , pbPadded :: {-# UNPACK #-} !Int   -- ^ Rounded up to a multiple of 64 (@0@ when empty).
  }

-- | Byte-for-byte equality over the unpadded payload
-- \([0, \mathrm{pbLen})\).
--
-- >>> fromByteString "Navidson" == ("Navidson" :: PaddedBuffer)
-- True
-- >>> fromByteString "Navidson" == fromByteString "Zampano"
-- False
instance Eq PaddedBuffer where
  {-# INLINE (==) #-}
  PaddedBuffer ba1 (I# len1) _ == PaddedBuffer ba2 (I# len2) _
    | isTrue# (len1 /=# len2) = False
    | isTrue# (len1 <=# 0#)   = True
    | otherwise               = isTrue# (compareByteArrays# ba1 0# ba2 0# len1 ==# 0#)

instance Show PaddedBuffer where
  showsPrec d pb =
    showParen (d > 10) $
      showString "fromByteString " . showsPrec 11 (toByteString pb)

-- | @PaddedBuffer@ is already spine- and payload-strict (an unlifted pinned
-- 'ByteArray#' plus two unpacked 'Int's), so 'rnf' is a zero-cost constant.
instance NFData PaddedBuffer where
  {-# INLINE rnf #-}
  rnf (PaddedBuffer !_ !_ !_) = ()

-- | UTF-8 'IsString' instance (matching @Data.Text.Encoding.encodeUtf8 . Data.Text.pack@,
-- without depending on @text@).
--
-- >>> toByteString ("K\x00F6nigsberg" :: PaddedBuffer)
-- "K\195\182nigsberg"
instance IsString PaddedBuffer where
  fromString = fromByteString . LBS.toStrict . BSB.toLazyByteString . BSB.stringUtf8

-- | Exact unpadded byte length of the input.
--
-- >>> let pb = fromByteString hallway
-- >>> (bufferLength pb, pbPadded pb)
-- (45,64)
-- >>> let emptyPb = fromByteString BS.empty
-- >>> (bufferLength emptyPb, pbPadded emptyPb)
-- (0,0)
{-# INLINE bufferLength #-}
bufferLength :: PaddedBuffer -> Int
bufferLength = pbLen

-- | Copy the full unpadded payload \([0, \mathrm{pbLen})\) into a strict
-- 'BS.ByteString'.
--
-- >>> toByteString (fromByteString "Ash Tree Lane")
-- "Ash Tree Lane"
{-# INLINE toByteString #-}
toByteString :: PaddedBuffer -> BS.ByteString
toByteString (PaddedBuffer ba (I# len#) _) = copySliceToByteString# ba 0# len#

-- | Strip a leading UTF-8 BOM (@0xEF 0xBB 0xBF@) if present.
--
-- >>> stripBomBS bomNote
-- "Zampano"
-- >>> stripBomBS "Navidson"
-- "Navidson"
{-# INLINE stripBomBS #-}
stripBomBS :: BS.ByteString -> BS.ByteString
stripBomBS bs
  | BS.length bs >= 3
  , BS.index bs 0 == 0xEF
  , BS.index bs 1 == 0xBB
  , BS.index bs 2 == 0xBF = BS.drop 3 bs
  | otherwise = bs

-- | Copy a strict 'BS.ByteString' into a 64-byte-aligned @PaddedBuffer@,
-- stripping a leading UTF-8 BOM (@0xEF 0xBB 0xBF@) if present.
--
-- >>> toByteString (fromByteStringStripBom bomNote)
-- "Zampano"
fromByteStringStripBom :: BS.ByteString -> PaddedBuffer
fromByteStringStripBom bs = fromByteString (stripBomBS bs)

-- | Copy a strict 'BS.ByteString' into a 64-byte-aligned @PaddedBuffer@
-- verbatim (preserving any leading UTF-8 BOM).
--
-- >>> sliceToByteString (fromByteString hallway) 0 13
-- "Ash Tree Lane"
-- >>> BS.length (toByteString (fromByteString bomNote))
-- 10
fromByteString :: BS.ByteString -> PaddedBuffer
fromByteString bs = unsafeDupablePerformIO (fromByteStringIO bs)

{-# INLINE paddedLen #-}
paddedLen :: Int -> Int
paddedLen len =
  -- Round up to the next multiple of 64 by adding 63 and clearing the low 6 bits.
  -- Example (8-bit view):
  --   len = 45 = 0b0010_1101 -> + 63 = 108 = 0b0110_1100
  --   0b0110_1100 & ~0b0011_1111 (0b1100_0000) = 0b0100_0000 = 64
  --   len = 0  -> 63 & ~63 = 0;  len = 64 -> 127 & ~63 = 64
  (len + 63) .&. complement 63

-- | Copy a strict 'BS.ByteString' into a 64-byte-aligned @PaddedBuffer@ in @IO@.
--
-- >>> pb <- fromByteStringIO "Navidson"
-- >>> toByteString pb
-- "Navidson"
fromByteStringIO :: BS.ByteString -> IO PaddedBuffer
fromByteStringIO (BSI.BS fptr bsLen) = do
  let !padded = paddedLen bsLen
      !alloc  = padded + 64
  withForeignPtr fptr $ \ptr -> IO $ \s0 ->
    case newAlignedPinnedByteArray# (unI# alloc) 64# s0 of
      (# s1, mba #) ->
        let !(Ptr addr#) = ptr
            !s2 = if bsLen > 0
                    then copyAddrToByteArray# addr# mba 0# (unI# bsLen) s1
                    else s1
            !s3 = setByteArray# mba (unI# bsLen) (unI# (alloc - bsLen)) 0x20# s2
        in case unsafeFreezeByteArray# mba s3 of
             (# s4, ba #) -> (# s4, PaddedBuffer ba bsLen padded #)
  where
    unI# (I# x) = x

-- | Fuse a carry 'BS.ByteString' and a new chunk 'BS.ByteString' directly into
-- a single 64-byte-aligned @PaddedBuffer@ in @IO@ with zero intermediate
-- 'BS.append'.
--
-- >>> pb <- fromByteStringPairIO "Ash Tree " "Lane"
-- >>> toByteString pb
-- "Ash Tree Lane"
fromByteStringPairIO
  :: BS.ByteString -- ^ @carry@ — leftover bytes from the previous chunk
  -> BS.ByteString -- ^ @chunk@ — new incoming chunk
  -> IO PaddedBuffer
fromByteStringPairIO carry@(BSI.BS fp1 len1) chunk@(BSI.BS fp2 len2)
  | len1 == 0 = fromByteStringIO chunk
  | len2 == 0 = fromByteStringIO carry
  | otherwise = do
      let !len    = len1 + len2
          !padded = paddedLen len
          !alloc  = padded + 64
      withForeignPtr fp1 $ \p1 ->
        withForeignPtr fp2 $ \p2 -> IO $ \s0 ->
          case newAlignedPinnedByteArray# (unI# alloc) 64# s0 of
            (# s1, mba #) ->
              let !(Ptr a1#) = p1
                  !(Ptr a2#) = p2
                  !s2 = copyAddrToByteArray# a1# mba 0# (unI# len1) s1
                  !s3 = copyAddrToByteArray# a2# mba (unI# len1) (unI# len2) s2
                  !s4 = setByteArray# mba (unI# len) (unI# (alloc - len)) 0x20# s3
              in case unsafeFreezeByteArray# mba s4 of
                   (# s5, ba #) -> (# s5, PaddedBuffer ba len padded #)
  where
    unI# (I# x) = x

-- | Pure wrapper around 'fromByteStringPairIO' fusing two 'BS.ByteString's
-- into one 64-byte-aligned @PaddedBuffer@ with zero intermediate 'BS.append'.
--
-- >>> toByteString (fromByteStringPair "Ash Tree " "Lane")
-- "Ash Tree Lane"
fromByteStringPair
  :: BS.ByteString -- ^ @carry@ — leftover bytes from the previous chunk
  -> BS.ByteString -- ^ @chunk@ — new incoming chunk
  -> PaddedBuffer
fromByteStringPair carry chunk = unsafeDupablePerformIO (fromByteStringPairIO carry chunk)

-- | Read a file into a 64-byte-aligned @PaddedBuffer@.
--
-- For regular seekable files, allocates a single pinned 64-byte-aligned buffer
-- and reads directly via 'hGetBuf' (avoiding an intermediate 'BS.ByteString'
-- copy). Falls back to 'BS.readFile' for non-seekable paths (e.g. pipes or
-- virtual files whose size cannot be queried).
readPaddedFile :: FilePath -> IO PaddedBuffer
readPaddedFile path =
  withBinaryFile path ReadMode $ \h -> do
    mSz <- (Just <$> hFileSize h) `catch` (\(_ :: IOException) -> pure Nothing)
    case mSz of
      Just szInteger
        | szInteger >= 0
        , szInteger <= toInteger (maxBound :: Int) - 128 -> do
            let !sz     = fromInteger szInteger :: Int
                !padded = paddedLen sz
                !alloc  = padded + 64
            (mbaBox, basePtr) <- IO $ \s0 ->
              case newAlignedPinnedByteArray# (unI# alloc) 64# s0 of
                (# s1, mba #) -> (# s1, (MutableByteArrayBox mba, Ptr (mutableByteArrayContents# mba)) #)
            !readBytes <- readAll h basePtr 0 sz
            -- Check if file grew while reading (e.g. virtual /proc file reporting 0)
            !extra <- if readBytes == sz then BS.hGetSome h 1 else pure BS.empty
            if BS.null extra
              then do
                let !finalPadded = paddedLen readBytes
                    !(MutableByteArrayBox mba) = mbaBox
                IO $ \s0 ->
                  let !s1 = setByteArray# mba (unI# readBytes) (unI# (alloc - readBytes)) 0x20# s0
                  in case unsafeFreezeByteArray# mba s1 of
                       (# s2, ba #) -> (# s2, PaddedBuffer ba readBytes finalPadded #)
              else do
                rest <- BS.hGetContents h
                let !(MutableByteArrayBox mba) = mbaBox
                prefix <- IO $ \s0 ->
                  case unsafeFreezeByteArray# mba s0 of
                    (# s1, ba #) -> (# s1, copySliceToByteString# ba 0# (unI# readBytes) #)
                fromByteStringIO (BS.concat [prefix, extra, rest])
      _ -> fromByteStringIO =<< BS.hGetContents h
  where
    unI# (I# x) = x

    readAll h basePtr !off !remBytes
      | remBytes <= 0 = pure off
      | otherwise = do
          n <- hGetBuf h (basePtr `plusPtr` off) remBytes
          if n == 0
            then pure off
            else readAll h basePtr (off + n) (remBytes - n)

data MutableByteArrayBox = MutableByteArrayBox (MutableByteArray# RealWorld)

-- | Copy a byte slice \([\mathrm{start}, \mathrm{end})\) out of a @PaddedBuffer@
-- into a strict 'BS.ByteString'. Indices are clamped to \([0, \mathrm{pbLen}]\).
--
-- >>> let pb = fromByteString hallway
-- >>> sliceToByteString pb 15 45
-- "five-and-a-half-minute hallway"
-- >>> sliceToByteString pb 38 100
-- "hallway"
sliceToByteString
  :: PaddedBuffer -- ^ @pb@ — source buffer
  -> Int          -- ^ @start@ — inclusive start byte index (clamped to @[0, pbLen]@)
  -> Int          -- ^ @end@ — exclusive end byte index (clamped to @[0, pbLen]@)
  -> BS.ByteString
sliceToByteString (PaddedBuffer ba rawLen _) start0 end0 =
  let !(I# s#) = max 0 start0
      !(I# e#) = min rawLen end0
  in copySliceToByteString# ba s# (e# -# s#)
