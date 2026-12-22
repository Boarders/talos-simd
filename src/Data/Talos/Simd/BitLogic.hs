{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE UnboxedTuples #-}

-- | Format-agnostic bit-parallel helpers for working with 64-bit block bitmasks:
--
-- * 'validBlockMask#' — drop trailing padding bits on the final partial block
-- * 'prefixXor#' — turn opening\/closing quote bits into an in-string mask
-- * 'escapeStep#' — find bytes escaped by backslashes (including across block boundaries)
-- * 'fastPopCnt64#' — count set bits inline without spilling SIMD registers
-- * 'writeBitIndexes#' — write the byte offsets of set bits into a @Word32@ array
--
-- === Inputs we use throughout the docstring examples:
--
-- >>> let quoteBits = 0x0000000000000081 :: Word64 -- quotes at bytes 0 and 7 (e.g. "\"coffee\"")
-- >>> let slashBits = 0x000000000000000E :: Word64 -- three backslashes at bytes 1, 2, 3
module Data.Talos.Simd.BitLogic
  ( w64#
  , validBlockMask#
  , prefixXor#
  , escapeStep#
  , fastPopCnt64#
  , writeBitIndexes#
  ) where

import GHC.Exts
import GHC.Word (Word64(..))

-- $setup
-- >>> :set -XMagicHash -XUnboxedTuples
-- >>> import Data.Talos.Simd.BitLogic
-- >>> import Data.Word (Word32, Word64)
-- >>> import GHC.Exts (Int(..), newByteArray#, readWord32Array#)
-- >>> import GHC.IO (IO(..))
-- >>> import GHC.Word (Word32(..), Word64(..))

-- | Unbox a 'Word64' literal or value to 'Word64#'.
--
-- >>> W64# (w64# 315)
-- 315
{-# INLINE w64# #-}
w64# :: Word64 -> Word64#
w64# (W64# x) = x

-- | Bitmask with bits \(0 \dots \min(64, \max(0, \mathrm{rawLen} - \mathrm{byteOff})) - 1\)
-- set to \(1\).
--
-- Masks off trailing padding bytes in the final 64-byte block so padding never
-- produces phantom matches (e.g. when the target delimiter is ASCII space @0x20@).
--
-- >>> W64# (validBlockMask# 0# 4#)
-- 15
-- >>> W64# (validBlockMask# 64# 64#)
-- 0
{-# INLINE validBlockMask# #-}
validBlockMask#
  :: Int# -- ^ @byteOff@ — current 64-byte block byte offset
  -> Int# -- ^ @rawLen@ — unpadded input length in bytes
  -> Word64#
validBlockMask# byteOff rawLen# =
  let !rem# = rawLen# -# byteOff
  in if isTrue# (rem# >=# 64#)
       then w64# 0xFFFFFFFFFFFFFFFF
       else if isTrue# (rem# <=# 0#)
         then w64# 0
         -- (1 << rem) - 1 sets the lowest `rem` bits to 1 (0 < rem < 64).
         -- Example: rem = 4 -> 0b0001_0000 - 1 = 0b0000_1111 = 0x0F (bits 0..3).
         else subWord64# (uncheckedShiftL64# (w64# 1) rem#) (w64# 1)

-- | Cumulative prefix XOR over a 64-bit word.
--
-- Bit \(i\) of the result is \(\bigoplus_{j=0}^{i} x_j\). Uses 6 GPR
-- shift-XOR steps.
--
-- >>> W64# (prefixXor# (w64# quoteBits)) -- bits 0..6 set (inside quotes)
-- 127
{-# INLINE prefixXor# #-}
prefixXor# :: Word64# -> Word64#
prefixXor# x0 =
  -- Doubling-stride XOR prefix sum (parallel Kogge-Stone scan).
  -- After step k (stride 2^k), bit i holds the XOR of the 2^(k+1) bits ending at i.
  -- After 6 steps (2^6 = 64), bit i holds x0[0] ^ x0[1] ^ ... ^ x0[i].
  --
  -- 8-bit example: quotes at bytes 0 and 7 -> x0 = 0b1000_0001 (0x81)
  --   x1 = 1000_0001 ^ 0000_0010 = 1000_0011  (stride 1)
  --   x2 = 1000_0011 ^ 0000_1100 = 1000_1111  (stride 2)
  --   x3 = 1000_1111 ^ 1111_0000 = 0111_1111  (stride 4 -> bits 0..6 set!)
  -- Opening quote toggles parity ON (1); closing quote at bit 7 cancels it back to 0.
  let !x1 = xor64# x0 (uncheckedShiftL64# x0 1#)
      !x2 = xor64# x1 (uncheckedShiftL64# x1 2#)
      !x3 = xor64# x2 (uncheckedShiftL64# x2 4#)
      !x4 = xor64# x3 (uncheckedShiftL64# x3 8#)
      !x5 = xor64# x4 (uncheckedShiftL64# x4 16#)
      !x6 = xor64# x5 (uncheckedShiftL64# x5 32#)
  in x6

-- | Branchless @simdjson@ escape scanner (@json_escape_scanner.h@).
--
-- Given the backslash bitmask for a 64-byte block and @nextIsEsc@
-- (\(\mathrm{nextIsEsc} \in \{0, 1\}\), equal to \(1\) iff byte 0 is escaped
-- by an unescaped trailing backslash at byte 63 of the previous block), returns
-- @(# escapedMask, nextIsEsc' #)@.
--
-- __Preconditions:__
--
-- * \(\mathrm{nextIsEsc} \in \{0, 1\}\).
--
-- >>> case escapeStep# (w64# slashBits) (w64# 0) of (# esc, carry #) -> (W64# esc, W64# carry)
-- (20,0)
{-# INLINE escapeStep# #-}
escapeStep#
  :: Word64# -- ^ @bsMask@ — 64-bit bitmask of backslash byte positions
  -> Word64# -- ^ @nextIsEsc@ — carry from previous block (@0@ or @1@)
  -> (# Word64#, Word64# #)
escapeStep# bsMask nextIsEsc =
  case eqWord64# bsMask (w64# 0) of
    1# -> (# nextIsEsc, w64# 0 #)
    _  ->
      -- Key idea: in any contiguous run of backslashes starting at bit k,
      -- alternating positions (k, k+2, ...) are ACTIVE escapes and (k+1, k+3, ...)
      -- are ESCAPED characters. Subtracting `potEsc` from `(maybeEsc | oddBits)`
      -- uses binary borrow/cancellation to flip alternating parity ONLY inside
      -- backslash runs, stopping cleanly at the first non-backslash byte!
      --
      -- 8-bit example: 3 backslashes at bits 1, 2, 3 (bsMask = 0b0000_1110 = 0x0E),
      --                nextIsEsc = 0 (bit 0 not escaped from previous block):
      --   oddBits    = 0b1010_1010 (0xAA: marks odd positions)
      --   potEsc     = 0b0000_1110 (0x0E: backslashes not themselves escaped at bit 0)
      --   maybeEsc   = 0b0001_1100 (0x1C: potEsc << 1 = bytes right after a backslash)
      --   maybe|odd  = 0b1011_1110 (0xBE)
      --   diff       = 0xBE - 0x0E = 0xB0 = 0b1011_0000
      --   escAndTerm = 0xB0 ^ 0xAA = 0x1A = 0b0001_1010
      --                (bits 1, 3 = active escapes; bit 4 = escaped terminator byte)
      --   escaped    = 0b0001_1010 ^ 0b0000_1110 = 0b0001_0100 (20 -> bits 2 and 4!)
      --   escapeCh   = 0b0001_1010 & 0b0000_1110 = 0b0000_1010 (active escapes: 1, 3)
      --   nextEsc'   = bit 63 of escapeCh (1 iff byte 63 is an unescaped backslash).
      --
      -- Compare with an even 2-backslash run (bits 1, 2 -> 0x06):
      --   maybeEsc   = 0x0C, maybe|odd = 0xAE, 0xAE - 0x06 = 0xA8,
      --   escAndTerm = 0xA8 ^ 0xAA = 0x02 (only bit 1 active),
      --   escaped    = 0x02 ^ 0x06 = 0x04 (only bit 2 escaped; bit 3 is NOT escaped).
      let !oddBits    = w64# 0xAAAAAAAAAAAAAAAA
          !potEsc     = and64# bsMask (not64# nextIsEsc)
          !maybeEsc   = uncheckedShiftL64# potEsc 1#
          !escAndTerm = xor64# (subWord64# (or64# maybeEsc oddBits) potEsc) oddBits
          !escaped    = xor64# escAndTerm (or64# bsMask nextIsEsc)
          !escapeCh   = and64# escAndTerm bsMask
          !nextEsc'   = uncheckedShiftRL64# escapeCh 63#
      in (# escaped, nextEsc' #)

-- | Inline branchless SWAR 64-bit population count.
--
-- Avoids GHC AArch64 NCG's out-of-line C call to @hs_popcnt64@, which would
-- clobber caller-saved NEON registers and cause stack spills inside hot SIMD
-- scanning loops.
--
-- >>> I# (fastPopCnt64# (w64# 0x8000000000000105)) -- bits 0, 2, 8, 63
-- 4
{-# INLINE fastPopCnt64# #-}
fastPopCnt64# :: Word64# -> Int#
fastPopCnt64# x0 =
  -- Parallel SWAR sideways-addition tree: 1-bit -> 2-bit -> 4-bit -> 8-bit counts,
  -- then one multiply sums all 8 byte counts into the top byte (bits 56..63).
  --
  -- 8-bit example: x0 = 0b1011_0101 (5 set bits)
  --   1) 2-bit pair counts: for any 2-bit pair `ab` (value 2a + b),
  --      (2a + b) - a = a + b (count of 1s in that pair, in [0..2]).
  --      x1 = x0 - ((x0 >> 1) & 0x55)
  --         = 10_11_01_01 - 01_01_00_00 = 01_10_01_01  (pair counts: 1, 2, 1, 1)
  --   2) 4-bit nibble counts: sum adjacent 2-bit fields (max 4, fits in 4 bits).
  --      x2 = (x1 & 0x33) + ((x1 >> 2) & 0x33)
  --         = 0010_0001 + 0001_0001 = 0011_0010        (nibble counts: 3, 2)
  --   3) 8-bit byte counts: sum adjacent 4-bit fields (max 8, fits in low 4 bits!).
  --      x3 = (x2 + (x2 >> 4)) & 0x0F = 0000_0101      (byte count: 5)
  --   4) Across all 8 bytes: multiplying by 0x0101010101010101 accumulates
  --      b0 + b1 + ... + b7 into byte 7 (max 64 < 256, never overflows);
  --      `>> 56` extracts that total.
  let !m55 = w64# 0x5555555555555555
      !m33 = w64# 0x3333333333333333
      !m0f = w64# 0x0F0F0F0F0F0F0F0F
      !m01 = w64# 0x0101010101010101
      !x1  = subWord64# x0 (and64# (uncheckedShiftRL64# x0 1#) m55)
      !x2  = plusWord64# (and64# x1 m33) (and64# (uncheckedShiftRL64# x1 2#) m33)
      !x3  = and64# (plusWord64# x2 (uncheckedShiftRL64# x2 4#)) m0f
  in word2Int# (word64ToWord# (uncheckedShiftRL64# (timesWord64# x3 m01) 56#))

-- | Extract the indices of all set bits of a 64-bit bitmask into a
-- 'MutableByteArray#' of 'Word32#' values in ascending order, each offset by
-- @base@.
--
-- Uses one 'bitReverse64#' + an unrolled 'clz64#' loop with zero C calls and
-- zero vector register spills.
--
-- __Preconditions:__
--
-- * \(0 \le \mathrm{outIdx}\)
-- * \((\mathrm{outIdx} + 64) \cdot 4 \le \mathrm{sizeofMutableByteArray\#}\;\mathrm{dst}\)
--   (writes up to \(4\) speculative @Word32@ slots when \(1 \le \mathrm{popcnt}\;\mathrm{bits0} < 4\),
--   so only indices \([\mathrm{outIdx}, \mathrm{outIdx}' - 1]\) hold valid offsets).
-- * \(\mathrm{base} + 63 < 2^{32}\) (offsets wrap modulo \(2^{32}\) for inputs exceeding \(4\text{ GiB}\)).
--
-- >>> case (315 :: Word32) of W32# base# -> IO $ \s0 -> case newByteArray# 256# s0 of (# s1, mba #) -> case writeBitIndexes# mba 0# base# (w64# quoteBits) s1 of (# s2, cnt #) -> case readWord32Array# mba 0# s2 of (# s3, o0 #) -> case readWord32Array# mba 1# s3 of (# s4, o1 #) -> (# s4, (I# cnt, W32# o0, W32# o1) #)
-- (2,315,322)
{-# INLINE writeBitIndexes# #-}
writeBitIndexes#
  :: MutableByteArray# s -- ^ @dst@ — output buffer of @Word32@ byte offsets
  -> Int#                -- ^ @outIdx@ — current output index (in @Word32@ units)
  -> Word32#             -- ^ @base@ — base byte offset of this 64-byte block
  -> Word64#             -- ^ @bits0@ — 64-bit bitmask of matching byte positions
  -> State# s
  -> (# State# s, Int# #)
writeBitIndexes# dst outIdx base bits0 s0 =
  case eqWord64# bits0 (w64# 0) of
    1# -> (# s0, outIdx #)
    _  ->
      -- Reversing the 64-bit word once (AArch64 `RBIT`) maps original LSB index i
      -- to MSB leading-zero count i (`clz64# rev0 == i`), avoiding `ctz` emulation
      -- (which would otherwise emit an `RBIT` on *every* iteration!).
      --
      -- Example: bits0 has bits 0 and 7 set (0x81) -> rev0 has bits 63 and 56 set:
      --   iter 1: clz(rev0) = 0  -> writes base+0, clears bit 63 (0x8000... >> 0)
      --   iter 2: clz(rev1) = 7  -> writes base+7, clears bit 56 (0x8000... >> 7)
      --   iter 3..4 (speculative): rev == 0 -> clz = 64 -> (64 & 63) = 0 -> rev' = 0;
      --   the returned index `outIdx + cnt#` ignores those 2 speculative slots.
      let !cnt# = fastPopCnt64# bits0
          !rev0 = bitReverse64# bits0
      in case write4# dst outIdx base rev0 s0 of
           (# s1, rev4 #) ->
             if isTrue# (cnt# <=# 4#)
               then (# s1, outIdx +# cnt# #)
               else
                 let !s2 = writeLoop# dst (outIdx +# 4#) base rev4 s1
                 in (# s2, outIdx +# cnt# #)
  where
    {-# INLINE write1# #-}
    write1# :: MutableByteArray# s -> Int# -> Word32# -> Word64# -> State# s -> (# State# s, Word64# #)
    write1# arr i b rev s =
      let !lzW# = clz64# rev
          !lzI# = word2Int# lzW#
          !val# = plusWord32# b (wordToWord32# lzW#)
          -- Mask shift count to [0..63] and clear via BIC (and-not) so
          -- speculative iterations when rev == 0 (lzI# == 64#) avoid shift UB
          -- and keep rev' == 0.
          !rev' = and64# rev (not64# (uncheckedShiftRL64# (w64# 0x8000000000000000) (andI# lzI# 63#)))
          !s'   = writeWord32Array# arr i val# s
      in (# s', rev' #)

    {-# INLINE write4# #-}
    write4# :: MutableByteArray# s -> Int# -> Word32# -> Word64# -> State# s -> (# State# s, Word64# #)
    write4# arr i b r0 s =
      case write1# arr i b r0 s of
        (# s1, r1 #) -> case write1# arr (i +# 1#) b r1 s1 of
          (# s2, r2 #) -> case write1# arr (i +# 2#) b r2 s2 of
            (# s3, r3 #) -> write1# arr (i +# 3#) b r3 s3

    writeLoop# :: MutableByteArray# s -> Int# -> Word32# -> Word64# -> State# s -> State# s
    writeLoop# arr i b r s =
      case eqWord64# r (w64# 0) of
        1# -> s
        _  -> case write1# arr i b r s of
          (# s1, r1 #) -> writeLoop# arr (i +# 1#) b r1 s1
