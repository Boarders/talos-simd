{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE MagicHash #-}

-- | Portable 64-bit SWAR (SIMD-Within-A-Register) byte primitives for 64-bit
-- little-endian architectures (x86_64, AArch64).
--
-- Operates on 8 packed little-endian bytes inside a single 'Word64#' register
-- using only scalar bit\/arithmetic primops.
--
-- === Inputs we use throughout the docstring examples:
--
-- >>> let monadW = W64# (indexWord64Array# (pbBytes (fromByteString "monad,id")) 0#)
-- >>> let nulW   = W64# (indexWord64Array# (pbBytes (fromByteString "functor\0")) 0#)
module Data.Talos.Simd.Swar
  ( w64#
  , splat64#
  , splat64W8#
  , hasZero8#
  , eqByte8#
  , matchCtrl8#
  , packMSB8#
  , combine8#
  , anyHighBit8x8#
  , firstMatchIndex8#
  ) where

import Data.Talos.Simd.BitLogic (w64#)
import GHC.Exts
import GHC.Word (Word8(..))

-- $setup
-- >>> :set -XMagicHash -XOverloadedStrings
-- >>> import Data.Talos.Simd.Buffer (PaddedBuffer(..), fromByteString)
-- >>> import Data.Talos.Simd.Swar
-- >>> import GHC.Exts (Int(..), indexWord64Array#)
-- >>> import GHC.Word (Word64(..))
-- >>> import Numeric (showHex)

-- | Broadcast the low 8 bits of a 'Word#' across all 8 byte lanes of a
-- 'Word64#'. Matches 'Data.Talos.Simd.Vec16.splat16#' naming and argument type.
--
-- >>> showHex (W64# (splat64# 0x0A##)) ""
-- "a0a0a0a0a0a0a0a"
{-# INLINE splat64# #-}
splat64# :: Word# -> Word64#
splat64# w# =
  -- Multiplying a single byte 0xBB by 0x0101010101010101 broadcasts it to all 8 lanes:
  --   0x2C * 0x0101010101010101 = 0x2C2C2C2C2C2C2C2C
  timesWord64# (wordToWord64# (and# w# 0xFF##)) (w64# 0x0101010101010101)

-- | Broadcast a 'Word8' across all 8 byte lanes of a 'Word64#'.
-- Matches 'Data.Talos.Simd.Vec16.splat16W8#' naming and argument type.
--
-- >>> showHex (W64# (splat64W8# 0x2C)) ""
-- "2c2c2c2c2c2c2c2c"
{-# INLINE splat64W8# #-}
splat64W8# :: Word8 -> Word64#
splat64W8# (W8# b#) =
  timesWord64# (wordToWord64# (word8ToWord# b#)) (w64# 0x0101010101010101)

-- | Borrow-free SWAR zero-byte detector.
--
-- Sets bit 7 (@0x80@) of byte lane \(k\) iff byte \(k = 0\); all other bits
-- are guaranteed \(0\). Safe even when adjacent bytes differ by 1 (such as
-- @(0x00, 0x01)@ or @\"#hashtag\"@).
--
-- >>> I# (firstMatchIndex8# (hasZero8# (w64# nulW)))
-- 7
{-# INLINE hasZero8# #-}
hasZero8# :: Word64# -> Word64#
hasZero8# x =
  -- Borrow-free SWAR zero-byte test (unlike the classic `(x - 0x0101...) & ~x & 0x8080...`,
  -- which borrows across lanes on adjacent bytes like [0x00, 0x01]: 0x0100 - 0x0101 = 0xFFFF!).
  --
  -- Here, masking each lane to 7 bits (`x & 0x7F...`) before adding `0x7F...` guarantees
  -- the sum per lane is at most 0x7F + 0x7F = 0xFE, so NO carry EVER crosses a byte boundary!
  -- Per byte lane b:
  --   b = 0x00:      (0x00 + 0x7F) | 0x00 = 0x7F -> bit 7 is 0 -> ~(...) & 0x80 = 0x80 (MATCH)
  --   b in 01..7F:   (b    + 0x7F) in 80..FE     -> bit 7 is 1 -> ~(...) & 0x80 = 0x00
  --   b in 80..FF:   `... | x` already sets bit 7 -> bit 7 is 1 -> ~(...) & 0x80 = 0x00
  and64#
    (not64# (or64# (plusWord64# (and64# x (w64# 0x7F7F7F7F7F7F7F7F))
                                (w64# 0x7F7F7F7F7F7F7F7F))
                   x))
    (w64# 0x8080808080808080)

-- | Compare each of the 8 bytes of @w@ against a splatted target byte @cSplat@.
-- Bit 7 (@0x80@) of lane \(k\) is \(1\) iff byte \(k\) equals the target byte;
-- all other bits are \(0\).
--
-- __Preconditions:__
--
-- * \(\mathrm{cSplat} = \mathrm{splat64\#}\;c\) (or \(\mathrm{splat64W8\#}\;c\)) for target byte \(c \in [0, 255]\).
--
-- >>> W64# (packMSB8# (eqByte8# (w64# monadW) (splat64W8# 0x2C)))
-- 32
{-# INLINE eqByte8# #-}
eqByte8#
  :: Word64# -- ^ @w@ — 8 packed little-endian bytes
  -> Word64# -- ^ @cSplat@ — splatted target byte
  -> Word64#
eqByte8# w cSplat =
  -- XOR turns every byte equal to c into 0x00 and every other byte into non-zero;
  -- hasZero8# then marks each 0x00 lane with 0x80.
  hasZero8# (xor64# w cSplat)

-- | Test each of the 8 bytes of @w@ for ASCII control characters
-- (\(b \le \mathrm{0x1F}\)): \((b \mathbin{\&} \mathrm{0xE0}) = 0\).
-- Bit 7 (@0x80@) of lane \(k\) is \(1\) iff byte \(k \le \mathrm{0x1F}\).
--
-- >>> I# (firstMatchIndex8# (matchCtrl8# (w64# nulW)))
-- 7
-- >>> I# (firstMatchIndex8# (matchCtrl8# (w64# monadW)))
-- 8
{-# INLINE matchCtrl8# #-}
matchCtrl8#
  :: Word64# -- ^ @w@ — 8 packed little-endian bytes
  -> Word64#
matchCtrl8# w =
  -- A byte b is in [0x00..0x1F] (0b000x_xxxx) iff its top 3 bits (0xE0 = 0b1110_0000)
  -- are all zero: (b & 0xE0) == 0.
  -- Example: '\n' (0x0A) & 0xE0 = 0x00 -> match; ' ' (0x20) & 0xE0 = 0x20 -> no match.
  hasZero8# (and64# w (w64# 0xE0E0E0E0E0E0E0E0))

-- | Compress the 8 byte MSBs of a SWAR mask into the lowest 8 bits (bits \(0..7\)).
--
-- __Preconditions:__
--
-- * Every byte lane of @m@ is in \(\{\mathrm{0x00}, \mathrm{0x80}\}\) (i.e. \(m \mathbin{\&} \mathrm{0x7F7F7F7F7F7F7F7F} = 0\)).
--
-- Exact for all \(2^8 = 256\) byte-MSB combinations on little-endian architectures.
--
-- >>> W64# (packMSB8# (eqByte8# (w64# monadW) (splat64W8# 0x64)))
-- 144
{-# INLINE packMSB8# #-}
packMSB8#
  :: Word64# -- ^ @m@ — SWAR byte-MSB mask (@0x00@ or @0x80@ per lane)
  -> Word64#
packMSB8# m =
  -- Magic multiply gathers the 8 byte-MSBs (at bit positions 7, 15, 23, 31, 39, 47, 55, 63)
  -- into the top byte (bits 56..63) in lane order!
  -- The multiplier 0x0002040810204081 = 2^0 + 2^7 + 2^14 + 2^21 + 2^28 + 2^35 + 2^42 + 2^49:
  --   lane 0 (bit  7) * 2^49 -> bit 56 (output bit 0)
  --   lane 1 (bit 15) * 2^42 -> bit 57 (output bit 1)
  --   lane 2 (bit 23) * 2^35 -> bit 58 (output bit 2)
  --   ...
  --   lane 7 (bit 63) * 2^0  -> bit 63 (output bit 7)
  -- All lower cross-terms land at bit <= 54 (sum < 2^55 < 2^56), so they NEVER carry
  -- into bit 56. Shifting right by 56 extracts [lane7 .. lane0] into bits [7..0].
  -- Example: m = 0x8000000000800000 (lanes 2 and 7) -> (m * magic) >> 56 = 0b1000_0100 = 0x84.
  uncheckedShiftRL64# (timesWord64# m (w64# 0x0002040810204081)) 56#

-- | Combine 8 SWAR byte-MSB masks (covering 64 contiguous bytes) into a single
-- 64-bit bitmask where bit \(i\) corresponds to byte \(i\).
--
-- __Preconditions:__
--
-- * Every input word \(m_k\) satisfies the 'packMSB8#' precondition (\(m_k \mathbin{\&} \mathrm{0x7F7F7F7F7F7F7F7F} = 0\)).
--
-- >>> let m = W64# (eqByte8# (w64# monadW) (splat64W8# 0x2C))
-- >>> W64# (combine8# (w64# m) (w64# m) (splat64# 0##) (splat64# 0##) (splat64# 0##) (splat64# 0##) (splat64# 0##) (splat64# 0##))
-- 8224
{-# INLINE combine8# #-}
combine8#
  :: Word64# -- ^ @m0@ — SWAR mask for bytes @0..7@
  -> Word64# -- ^ @m1@ — SWAR mask for bytes @8..15@
  -> Word64# -- ^ @m2@ — SWAR mask for bytes @16..23@
  -> Word64# -- ^ @m3@ — SWAR mask for bytes @24..31@
  -> Word64# -- ^ @m4@ — SWAR mask for bytes @32..39@
  -> Word64# -- ^ @m5@ — SWAR mask for bytes @40..47@
  -> Word64# -- ^ @m6@ — SWAR mask for bytes @48..55@
  -> Word64# -- ^ @m7@ — SWAR mask for bytes @56..63@
  -> Word64#
combine8# m0 m1 m2 m3 m4 m5 m6 m7 =
  let !b0 = packMSB8# m0
      !b1 = uncheckedShiftL64# (packMSB8# m1) 8#
      !b2 = uncheckedShiftL64# (packMSB8# m2) 16#
      !b3 = uncheckedShiftL64# (packMSB8# m3) 24#
      !b4 = uncheckedShiftL64# (packMSB8# m4) 32#
      !b5 = uncheckedShiftL64# (packMSB8# m5) 40#
      !b6 = uncheckedShiftL64# (packMSB8# m6) 48#
      !b7 = uncheckedShiftL64# (packMSB8# m7) 56#
  in or64# (or64# (or64# b0 b1) (or64# b2 b3))
           (or64# (or64# b4 b5) (or64# b6 b7))

-- | Fast ASCII check across 8 'Word64#' words (64 bytes).
--
-- Returns \(0\) iff all 64 bytes have bit 7 clear (pure ASCII \(0x00..0x7F\)),
-- and a non-zero 'Word64#' otherwise.
--
-- >>> let w = w64# monadW in W64# (anyHighBit8x8# w w w w w w w w)
-- 0
{-# INLINE anyHighBit8x8# #-}
anyHighBit8x8#
  :: Word64# -- ^ @w0@ — bytes @0..7@
  -> Word64# -- ^ @w1@ — bytes @8..15@
  -> Word64# -- ^ @w2@ — bytes @16..23@
  -> Word64# -- ^ @w3@ — bytes @24..31@
  -> Word64# -- ^ @w4@ — bytes @32..39@
  -> Word64# -- ^ @w5@ — bytes @40..47@
  -> Word64# -- ^ @w6@ — bytes @48..55@
  -> Word64# -- ^ @w7@ — bytes @56..63@
  -> Word64#
anyHighBit8x8# w0 w1 w2 w3 w4 w5 w6 w7 =
  let !orAll = or64# (or64# (or64# w0 w1) (or64# w2 w3))
                     (or64# (or64# w4 w5) (or64# w6 w7))
  in and64# orAll (w64# 0x8080808080808080)

-- | Return the byte index (\(0 \dots 7\)) of the first matched lane in a SWAR
-- mask produced by 'hasZero8#', 'eqByte8#', or 'matchCtrl8#' (or their bitwise
-- OR), or \(8\) if no lane matched.
--
-- >>> I# (firstMatchIndex8# (eqByte8# (w64# monadW) (splat64W8# 0x2C)))
-- 5
-- >>> I# (firstMatchIndex8# (eqByte8# (w64# monadW) (splat64W8# 0x7A)))
-- 8
{-# INLINE firstMatchIndex8# #-}
firstMatchIndex8#
  :: Word64# -- ^ @mask@ — SWAR match mask (@0x00@ or @0x80@ per lane)
  -> Int#
firstMatchIndex8# mask =
  case eqWord64# mask (w64# 0) of
    1# -> 8#
    -- On little-endian, a matched byte at lane k sets bit (8*k + 7) (0x80 in byte k).
    -- Counting trailing zeros gives 8*k + 7, and dividing by 8 (`>> 3`) recovers k!
    -- Example: match at lane 5 -> bit 47 set -> ctz64# = 47 -> 47 >> 3 = 5.
    _  -> word2Int# (ctz64# mask) `uncheckedIShiftRL#` 3#
