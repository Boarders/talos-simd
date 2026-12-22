{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE UnboxedTuples #-}

-- | Zero-CAF [RFC 3629](https://datatracker.ietf.org/doc/html/rfc3629) UTF-8
-- validation DFA and unboxed UTF-8 codepoint encoder.
--
-- Designed to pair with the ASCII fast-path checks in "Data.Talos.Simd.Vec16"
-- ('Data.Talos.Simd.Vec16.anyHighBit4x16#') and "Data.Talos.Simd.Swar"
-- ('Data.Talos.Simd.Swar.anyHighBit8x8#'): pure-ASCII 64-byte blocks stay in
-- 'Utf8Accept#' with zero per-byte work, while non-ASCII blocks fall through to
-- 'validateUtf8Block#' or 'validateUtf8Block64#'.
--
-- === Inputs we use throughout the docstring examples:
--
-- >>> let koenigsberg = "K\xC3\xB6nigsberg (1781)" :: BS.ByteString
-- >>> let overlong    = "noumenon\xC0\xAF" :: BS.ByteString
module Data.Talos.Simd.Utf8
  ( pattern Utf8Accept#
  , pattern Utf8Reject#
  , stepUtf8#
  , validateUtf8Block#
  , validateUtf8Block64#
  , validateUtf8Range#
  , validateUtf8BS
  , writeUtf8#
  ) where

import qualified Data.ByteString as BS
import qualified Data.ByteString.Internal as BSI
import Data.Talos.Simd.BitLogic (w64#)
import Foreign.ForeignPtr (withForeignPtr)
import GHC.Exts
import GHC.IO (unsafeDupablePerformIO)

-- $setup
-- >>> :set -XMagicHash -XOverloadedStrings -XPatternSynonyms -XUnboxedTuples
-- >>> import qualified Data.ByteString as BS
-- >>> import Data.Talos.Simd.Buffer (PaddedBuffer(..), fromByteString)
-- >>> import Data.Talos.Simd.Bytes (copySliceToByteString#)
-- >>> import Data.Talos.Simd.Utf8
-- >>> import GHC.Exts (Int(..), newByteArray#, unsafeFreezeByteArray#)
-- >>> import GHC.IO (IO(..))

-- | UTF-8 validator state: clean codepoint boundary (ACCEPT).
pattern Utf8Accept# :: Int#
pattern Utf8Accept# = 0#

-- | UTF-8 validator state: absorbing error state (REJECT).
pattern Utf8Reject# :: Int#
pattern Utf8Reject# = 12#

-- | Single-byte transition of the RFC 3629 UTF-8 state machine.
--
-- * State @0#@ ('Utf8Accept#'): ready for a new codepoint
-- * States @1#..7#@: awaiting 1..3 continuation bytes (with tightened range
--   checks for @0xE0@, @0xED@ surrogates, @0xF0@, and @0xF4@ > U+10FFFF)
-- * State @12#@ ('Utf8Reject#'): absorbing error state
--
-- __Preconditions:__
--
-- * \(0 \le b \le 255\)
--
-- >>> I# (stepUtf8# (stepUtf8# Utf8Accept# 0xC3#) 0xB6#)
-- 0
-- >>> I# (stepUtf8# Utf8Accept# 0xC0#)
-- 12
{-# INLINE stepUtf8# #-}
stepUtf8#
  :: Int# -- ^ @st@ — current DFA state ('Utf8Accept#', @1#..7#@, or 'Utf8Reject#')
  -> Int# -- ^ @b@ — input byte value (\(0 \le b \le 255\))
  -> Int#
stepUtf8# st b =
  -- RFC 3629 UTF-8 bit layouts:
  --   1-byte (U+0000..U+007F):   0xxxxxxx
  --   2-byte (U+0080..U+07FF):   110xxxxx 10xxxxxx            (lead 0xC2..0xDF; 0xC0..0xC1 overlong)
  --   3-byte (U+0800..U+FFFF):   1110xxxx 10xxxxxx 10xxxxxx   (0xE0 needs 2nd >= 0xA0; 0xED needs <= 0x9F to ban surrogates)
  --   4-byte (U+10000..U+10FFFF):11110xxx 10xxxxxx^3          (0xF0 needs 2nd >= 0x90; 0xF4 needs <= 0x8F to cap <= U+10FFFF)
  -- States 1..3 expect 1..3 normal continuation bytes (0x80..0xBF).
  -- States 4..7 enforce the tightened first-continuation ranges for 0xE0, 0xED, 0xF0, 0xF4.
  case st of
    0# ->
      if isTrue# (b <=# 0x7F#) then 0#
      else if isTrue# (b >=# 0xC2#) && isTrue# (b <=# 0xDF#) then 1#
      else if isTrue# (b ==# 0xE0#) then 4#
      else if isTrue# (b >=# 0xE1#) && isTrue# (b <=# 0xEC#) then 2#
      else if isTrue# (b ==# 0xED#) then 5#
      else if isTrue# (b >=# 0xEE#) && isTrue# (b <=# 0xEF#) then 2#
      else if isTrue# (b ==# 0xF0#) then 6#
      else if isTrue# (b >=# 0xF1#) && isTrue# (b <=# 0xF3#) then 3#
      else if isTrue# (b ==# 0xF4#) then 7#
      else 12#
    1# -> if isTrue# (b >=# 0x80#) && isTrue# (b <=# 0xBF#) then 0# else 12#
    2# -> if isTrue# (b >=# 0x80#) && isTrue# (b <=# 0xBF#) then 1# else 12#
    3# -> if isTrue# (b >=# 0x80#) && isTrue# (b <=# 0xBF#) then 2# else 12#
    4# -> if isTrue# (b >=# 0xA0#) && isTrue# (b <=# 0xBF#) then 1# else 12#
    5# -> if isTrue# (b >=# 0x80#) && isTrue# (b <=# 0x9F#) then 1# else 12#
    6# -> if isTrue# (b >=# 0x90#) && isTrue# (b <=# 0xBF#) then 2# else 12#
    7# -> if isTrue# (b >=# 0x80#) && isTrue# (b <=# 0x8F#) then 2# else 12#
    _  -> 12#

-- | Advance the RFC 3629 UTF-8 state machine across
-- \([\mathrm{off}, \mathrm{endOff})\) in @ba@, starting from state @st0@.
-- Stops early upon entering 'Utf8Reject#'.
--
-- Marked @NOINLINE@ so the cold DFA is never duplicated into hot SIMD\/SWAR
-- ASCII-fast-path loops, while still passing all unboxed arguments and results
-- in registers with zero heap allocation.
--
-- __Preconditions__ (when \(\mathrm{off} < \mathrm{endOff}\)):
--
-- * \(0 \le \mathrm{off}\)
-- * \(\mathrm{endOff} \le \mathrm{sizeofByteArray\#}\;\mathrm{ba}\)
--
-- >>> let pb = fromByteString koenigsberg
-- >>> I# (validateUtf8Block# (pbBytes pb) 0# 18# Utf8Accept#)
-- 0
{-# NOINLINE validateUtf8Block# #-}
validateUtf8Block#
  :: ByteArray# -- ^ @ba@ — input byte array
  -> Int#       -- ^ @off@ — inclusive start byte offset
  -> Int#       -- ^ @endOff@ — exclusive end byte offset
  -> Int#       -- ^ @st0@ — initial DFA state
  -> Int#
validateUtf8Block# ba off endOff st0 = go off st0
  where
    go p st
      | isTrue# (p >=# endOff)       = st
      | isTrue# (st ==# Utf8Reject#) = Utf8Reject#
      | otherwise =
          let !b   = word2Int# (word8ToWord# (indexWord8Array# ba p))
              !st' = stepUtf8# st b
          in go (p +# 1#) st'

-- | Fixed 64-byte specialization of 'validateUtf8Block#' over
-- \([\mathrm{off}, \mathrm{off} + 64)\) (for space-padded 64-byte blocks).
--
-- __Preconditions:__
--
-- * \(0 \le \mathrm{off}\)
-- * \(\mathrm{off} + 64 \le \mathrm{sizeofByteArray\#}\;\mathrm{ba}\)
--
-- >>> let pb = fromByteString koenigsberg
-- >>> I# (validateUtf8Block64# (pbBytes pb) 0# Utf8Accept#)
-- 0
{-# INLINE validateUtf8Block64# #-}
validateUtf8Block64#
  :: ByteArray# -- ^ @ba@ — input byte array
  -> Int#       -- ^ @off@ — block start byte offset
  -> Int#       -- ^ @st0@ — initial DFA state
  -> Int#
validateUtf8Block64# ba off st0 = validateUtf8Block# ba off (off +# 64#) st0

-- | Cold UTF-8 validation over an arbitrary byte range
-- \([\mathrm{startOff}, \mathrm{endOff})\) with an 8-byte SWAR ASCII fast-path.
--
-- Returns @-1#@ if the range is valid RFC 3629 UTF-8, or the first failing byte
-- offset (\(\ge 0\)) if invalid (or \(\mathrm{endOff} - 1\) if a multi-byte
-- sequence is truncated at \(\mathrm{endOff}\)).
--
-- __Preconditions__ (when \(\mathrm{startOff} < \mathrm{endOff}\)):
--
-- * \(0 \le \mathrm{startOff}\)
-- * \(\mathrm{endOff} \le \mathrm{sizeofByteArray\#}\;\mathrm{ba}\)
--
-- >>> let pbOk = fromByteString koenigsberg
-- >>> I# (validateUtf8Range# (pbBytes pbOk) 0# 18#)
-- -1
-- >>> let pbBad = fromByteString overlong
-- >>> I# (validateUtf8Range# (pbBytes pbBad) 0# 10#)
-- 8
{-# NOINLINE validateUtf8Range# #-}
validateUtf8Range#
  :: ByteArray# -- ^ @ba@ — input byte array
  -> Int#       -- ^ @startOff@ — inclusive start byte offset
  -> Int#       -- ^ @endOff@ — exclusive end byte offset
  -> Int#
validateUtf8Range# ba startOff endOff = goFast startOff Utf8Accept#
  where
    goFast p st
      | isTrue# (p >=# endOff) =
          if isTrue# (st ==# Utf8Accept#) then -1# else endOff -# 1#
      | isTrue# (st ==# Utf8Accept#) && isTrue# (p +# 8# <=# endOff) =
          -- 8-byte SWAR ASCII fast-path: bit 7 is 0 in all 8 bytes iff (w & 0x8080...) == 0,
          -- meaning every byte is in [0x00..0x7F] and leaves Utf8Accept# unchanged.
          let !w = indexWord8ArrayAsWord64# ba p
          in case eqWord64# (and64# w (w64# 0x8080808080808080)) (w64# 0) of
               1# -> goFast (p +# 8#) Utf8Accept#
               _  -> goScalar p (p +# 8#) Utf8Accept#
      | otherwise =
          let !b   = word2Int# (word8ToWord# (indexWord8Array# ba p))
              !st' = stepUtf8# st b
          in if isTrue# (st' ==# Utf8Reject#)
               then p
               else goFast (p +# 1#) st'

    goScalar p stop st
      | isTrue# (p >=# stop) = goFast p st
      | otherwise =
          let !b   = word2Int# (word8ToWord# (indexWord8Array# ba p))
              !st' = stepUtf8# st b
          in if isTrue# (st' ==# Utf8Reject#)
               then p
               else goScalar (p +# 1#) stop st'

-- | Validate an entire strict 'BS.ByteString' as RFC 3629 UTF-8 with zero
-- copying and an 8-byte SWAR ASCII fast-path.
--
-- >>> validateUtf8BS koenigsberg
-- True
-- >>> validateUtf8BS overlong
-- False
validateUtf8BS :: BS.ByteString -> Bool
validateUtf8BS (BSI.BS fptr (I# len#)) = unsafeDupablePerformIO $
  withForeignPtr fptr $ \(Ptr addr#) -> pure $! goFast addr# 0# Utf8Accept#
  where
    goFast :: Addr# -> Int# -> Int# -> Bool
    goFast addr# p st
      | isTrue# (st ==# Utf8Reject#) = False
      | isTrue# (p >=# len#)         = isTrue# (st ==# Utf8Accept#)
      | isTrue# (st ==# Utf8Accept#) && isTrue# (p +# 8# <=# len#) =
          let !w = indexWord8OffAddrAsWord64# addr# p
          in case eqWord64# (and64# w (w64# 0x8080808080808080)) (w64# 0) of
               1# -> goFast addr# (p +# 8#) Utf8Accept#
               _  -> goScalar addr# p (p +# 8#) Utf8Accept#
      | otherwise =
          let !b   = word2Int# (word8ToWord# (indexWord8OffAddr# addr# p))
              !st' = stepUtf8# st b
          in goFast addr# (p +# 1#) st'

    goScalar :: Addr# -> Int# -> Int# -> Int# -> Bool
    goScalar addr# p stop st
      | isTrue# (st ==# Utf8Reject#) = False
      | isTrue# (p >=# stop)         = goFast addr# p st
      | otherwise =
          let !b   = word2Int# (word8ToWord# (indexWord8OffAddr# addr# p))
              !st' = stepUtf8# st b
          in goScalar addr# (p +# 1#) stop st'

-- | Encode a valid Unicode scalar value @cp@ as 1..4 UTF-8 bytes at @out@ in
-- @dst@, returning the updated state token and output byte offset.
--
-- __Preconditions:__
--
-- * \(\mathrm{cp} \in [0, \mathrm{0xD7FF}] \cup [\mathrm{0xE000}, \mathrm{0x10FFFF}]\)
-- * \(0 \le \mathrm{out}\)
-- * \(\mathrm{out} + 4 \le \mathrm{sizeofMutableByteArray\#}\;\mathrm{dst}\)
--
-- >>> IO $ \s0 -> case newByteArray# 4# s0 of (# s1, mba #) -> case writeUtf8# mba 0# 0x00F6# s1 of (# s2, n #) -> case unsafeFreezeByteArray# mba s2 of (# s3, ba #) -> (# s3, BS.unpack (copySliceToByteString# ba 0# n) #)
-- [195,182]
{-# INLINE writeUtf8# #-}
writeUtf8#
  :: MutableByteArray# s -- ^ @dst@ — output mutable byte array
  -> Int#                -- ^ @out@ — starting byte write offset
  -> Int#                -- ^ @cp@ — Unicode scalar codepoint
  -> State# s
  -> (# State# s, Int# #)
writeUtf8# dst out cp s
  -- Slice the codepoint bits from MSB to LSB into 6-bit (0x3F) continuation chunks
  -- prefixed with 0b10xxxxxx (0x80), and put the remaining top bits under the header:
  --   2-byte: 110_xxxxx  10_xxxxxx            (e.g. U+00F6 'ö' = 0b000_11_110110 -> 0b110_00011 (0xC3), 0b10_110110 (0xB6))
  --   3-byte: 1110_xxxx  10_xxxxxx  10_xxxxxx
  --   4-byte: 11110_xxx  10_xxxxxx  10_xxxxxx  10_xxxxxx
  | isTrue# (cp <# 0x80#) =
      let !s1 = writeWord8Array# dst out (wordToWord8# (int2Word# cp)) s
      in (# s1, out +# 1# #)
  | isTrue# (cp <# 0x800#) =
      let !b0 = 0xC0# `orI#` (cp `uncheckedIShiftRL#` 6#)
          !b1 = 0x80# `orI#` (cp `andI#` 0x3F#)
          !s1 = writeWord8Array# dst out (wordToWord8# (int2Word# b0)) s
          !s2 = writeWord8Array# dst (out +# 1#) (wordToWord8# (int2Word# b1)) s1
      in (# s2, out +# 2# #)
  | isTrue# (cp <# 0x10000#) =
      let !b0 = 0xE0# `orI#` (cp `uncheckedIShiftRL#` 12#)
          !b1 = 0x80# `orI#` ((cp `uncheckedIShiftRL#` 6#) `andI#` 0x3F#)
          !b2 = 0x80# `orI#` (cp `andI#` 0x3F#)
          !s1 = writeWord8Array# dst out (wordToWord8# (int2Word# b0)) s
          !s2 = writeWord8Array# dst (out +# 1#) (wordToWord8# (int2Word# b1)) s1
          !s3 = writeWord8Array# dst (out +# 2#) (wordToWord8# (int2Word# b2)) s2
      in (# s3, out +# 3# #)
  | otherwise =
      let !b0 = 0xF0# `orI#` (cp `uncheckedIShiftRL#` 18#)
          !b1 = 0x80# `orI#` ((cp `uncheckedIShiftRL#` 12#) `andI#` 0x3F#)
          !b2 = 0x80# `orI#` ((cp `uncheckedIShiftRL#` 6#) `andI#` 0x3F#)
          !b3 = 0x80# `orI#` (cp `andI#` 0x3F#)
          !s1 = writeWord8Array# dst out (wordToWord8# (int2Word# b0)) s
          !s2 = writeWord8Array# dst (out +# 1#) (wordToWord8# (int2Word# b1)) s1
          !s3 = writeWord8Array# dst (out +# 2#) (wordToWord8# (int2Word# b2)) s2
          !s4 = writeWord8Array# dst (out +# 3#) (wordToWord8# (int2Word# b3)) s3
      in (# s4, out +# 4# #)
