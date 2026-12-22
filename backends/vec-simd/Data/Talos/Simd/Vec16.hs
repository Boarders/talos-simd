{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE UnboxedTuples #-}
-- Work around GHC 10 -g2 DWARF SourceNote ticks wrapping shuffleWord8X16#
-- index literals ("Vector shuffle: shuffle indices must be literals, 0 <= i < 32").
{-# OPTIONS_GHC -g0 #-}

-- | Pure-Haskell 128-bit SIMD ('Word8X16#') byte-vector primitives for
-- GHC >= 10.0 on 64-bit little-endian targets (AArch64 NEON, x86_64 SSE\/AVX).
--
-- Selected by Cabal when @flag(simd)@ is enabled (default). When built with
-- @-f-simd@ (e.g. for GHCi bytecode or HLS on GHC 9.x), Cabal swaps in the
-- SWAR-only stub instead.
--
-- === Inputs we use throughout the docstring examples:
--
-- >>> let houseBuf = fromByteString "spiral\nminotaur!"
module Data.Talos.Simd.Vec16
  ( simdAvailable
  , splat16#
  , splat16W8#
  , bitMask16#
  , zeroToMask16#
  , eqVec16#
  , eqByte16#
  , matchCtrl16#
  , pairOr#
  , reduce4to16#
  , finishPairMasks#
  , finishSingleMask#
  , anyHighBit4x16#
  , unpackMask16#
  , anyMatch16#
  , firstMatchIndex16#
  ) where

import Data.Talos.Simd.BitLogic (w64#)
import GHC.Exts
  ( Int#, Word#, Word64#, Word8X16#, Word64X2#
  , unsafeCoerce#, isTrue#, (+#), uncheckedIShiftRL#
  , word2Int#, wordToWord8#, wordToWord64#
  , and64#, eqWord64#, neWord64#, or64#, ctz64#
  , broadcastWord8X16#, packWord8X16#, unpackWord64X2#
  , minusWord8X16#
  )
import GHC.Prim
  ( andWord8X16#, orWord8X16#, xorWord8X16#
  , minWord8X16#, shuffleWord8X16#
  )
import GHC.Word (Word8(..))

-- $setup
-- >>> :set -XMagicHash -XOverloadedStrings -XUnboxedTuples -fobject-code
-- >>> import Data.Talos.Simd.Buffer (PaddedBuffer(..), fromByteString)
-- >>> import Data.Talos.Simd.Vec16
-- >>> import GHC.Exts (Int(..), indexWord8ArrayAsWord8X16#)
-- >>> import GHC.Word (Word64(..))

-- | Whether native 128-bit pure-Haskell SIMD primops are enabled in this build.
--
-- >>> simdAvailable
-- True
simdAvailable :: Bool
simdAvailable = True

-- | Broadcast the low 8 bits of a 'Word#' across all 16 lanes of a 'Word8X16#'.
-- Matches 'Data.Talos.Simd.Swar.splat64#' naming and argument type.
--
-- >>> let v = indexWord8ArrayAsWord8X16# (pbBytes houseBuf) 0# in I# (firstMatchIndex16# (eqVec16# (splat16# 1##) (splat16# 0x0A##) v))
-- 6
{-# INLINE splat16# #-}
splat16# :: Word# -> Word8X16#
splat16# w = broadcastWord8X16# (wordToWord8# w)

-- | Broadcast a 'Word8' across all 16 lanes of a 'Word8X16#'.
-- Matches 'Data.Talos.Simd.Swar.splat64W8#' naming and argument type.
--
-- >>> let v = indexWord8ArrayAsWord8X16# (pbBytes houseBuf) 0# in I# (firstMatchIndex16# (eqVec16# (splat16# 1##) (splat16W8# 0x6D) v))
-- 7
{-# INLINE splat16W8# #-}
splat16W8# :: Word8 -> Word8X16#
splat16W8# (W8# b#) = broadcastWord8X16# b#

-- | Constant 16-byte bit-position weight vector
-- @[0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x01, ..., 0x80]@
-- used by 'reduce4to16#' to pack 64 byte masks into a 'Word64#' bitmask.
{-# INLINE bitMask16# #-}
bitMask16# :: (# #) -> Word8X16#
bitMask16# (# #) = packWord8X16#
  (# wordToWord8# 0x01##, wordToWord8# 0x02##, wordToWord8# 0x04##, wordToWord8# 0x08##
   , wordToWord8# 0x10##, wordToWord8# 0x20##, wordToWord8# 0x40##, wordToWord8# 0x80##
   , wordToWord8# 0x01##, wordToWord8# 0x02##, wordToWord8# 0x04##, wordToWord8# 0x08##
   , wordToWord8# 0x10##, wordToWord8# 0x20##, wordToWord8# 0x40##, wordToWord8# 0x80## #)

-- | Convert zero byte lanes of @d@ to @0xFF@ and all non-zero lanes to @0x00@.
--
-- Emits 2 NEON instructions: @umin.16b@, @sub.16b@.
--
-- __Preconditions:__
--
-- * \(\mathrm{vOne} = \mathrm{splat16\#}\;1\)
{-# INLINE zeroToMask16# #-}
zeroToMask16#
  :: Word8X16# -- ^ @vOne@ — splatted @0x01@ vector ('splat16#' @1##@)
  -> Word8X16# -- ^ @d@ — 16 input bytes
  -> Word8X16#
zeroToMask16# vOne d =
  -- Unsigned byte-lane emulation of CMEQ/PCMPEQB against 0 (which GHC 10 lacks):
  --   d == 0 -> min(0, 1) - 1 = 0 - 1 = 0xFF (mod 256 wraparound!)
  --   d >= 1 -> min(d, 1) - 1 = 1 - 1 = 0x00
  -- Example: d = [0x00, 0x01, 0x2C, 0xFF] -> min = [0,1,1,1] -> sub 1 = [0xFF, 0x00, 0x00, 0x00].
  minusWord8X16# (minWord8X16# d vOne) vOne

-- | Exact 16-byte equality against a pre-splatted vector @vTarget@, producing
-- @0xFF@ for matching lanes and @0x00@ for non-matching lanes.
--
-- Emits 3 NEON instructions: @eor.16b@, @umin.16b@, @sub.16b@.
--
-- __Preconditions:__
--
-- * \(\mathrm{vOne} = \mathrm{splat16\#}\;1\)
--
-- >>> let v = indexWord8ArrayAsWord8X16# (pbBytes houseBuf) 0# in anyMatch16# (eqVec16# (splat16# 1##) (splat16W8# 0x21) v)
-- True
{-# INLINE eqVec16# #-}
eqVec16#
  :: Word8X16# -- ^ @vOne@ — splatted @0x01@ vector ('splat16#' @1##@)
  -> Word8X16# -- ^ @vTarget@ — splatted target byte vector
  -> Word8X16# -- ^ @v@ — 16 input bytes
  -> Word8X16#
eqVec16# vOne vTarget v = zeroToMask16# vOne (xorWord8X16# v vTarget)

-- | Exact 16-byte equality against a constant byte @target#@, producing @0xFF@
-- for matching lanes and @0x00@ for non-matching lanes.
--
-- __Preconditions:__
--
-- * \(\mathrm{vOne} = \mathrm{splat16\#}\;1\)
--
-- >>> let v = indexWord8ArrayAsWord8X16# (pbBytes houseBuf) 0# in I# (firstMatchIndex16# (eqByte16# (splat16# 1##) 0x21## v))
-- 15
{-# INLINE eqByte16# #-}
eqByte16#
  :: Word8X16# -- ^ @vOne@ — splatted @0x01@ vector ('splat16#' @1##@)
  -> Word#     -- ^ @target@ — target byte (low 8 bits)
  -> Word8X16# -- ^ @v@ — 16 input bytes
  -> Word8X16#
eqByte16# vOne target v = eqVec16# vOne (splat16# target) v

-- | Classify 16 bytes for ASCII control characters (\(b \le \mathrm{0x1F}\)):
-- \((b \mathbin{\&} \mathrm{0xE0}) = 0\), producing @0xFF@ for control bytes
-- and @0x00@ otherwise.
--
-- __Preconditions:__
--
-- * \(\mathrm{vOne} = \mathrm{splat16\#}\;1\)
--
-- >>> let v = indexWord8ArrayAsWord8X16# (pbBytes houseBuf) 0# in I# (firstMatchIndex16# (matchCtrl16# (splat16# 1##) v))
-- 6
{-# INLINE matchCtrl16# #-}
matchCtrl16#
  :: Word8X16# -- ^ @vOne@ — splatted @0x01@ vector ('splat16#' @1##@)
  -> Word8X16# -- ^ @v@ — 16 input bytes
  -> Word8X16#
matchCtrl16# vOne v = zeroToMask16# vOne (andWord8X16# v (splat16# 0xE0##))

-- | Pairwise OR of adjacent bytes across @(a, b)@: @UZP1@ + @UZP2@ + @ORR@.
--
-- Lane \(k \in [0, 7]\) of the result is \(a_{2k} \mathbin{|} a_{2k+1}\), and
-- lane \(8 + k\) is \(b_{2k} \mathbin{|} b_{2k+1}\).
--
-- __Note on @-g2@ DWARF builds:__ Because 'pairOr#' is marked @INLINE@,
-- downstream @+simd@ modules that inline 'pairOr#' (directly or via
-- 'reduce4to16#', 'finishPairMasks#', or 'finishSingleMask#') and are compiled
-- with @--ghc-options="-g2"@ should also add @\{\-\# OPTIONS_GHC -g0 \#\-\}@
-- to avoid GHC 10 wrapping @shuffleWord8X16#@ index literals in @SourceNote@
-- ticks.
{-# INLINE pairOr# #-}
pairOr#
  :: Word8X16# -- ^ @a@ — first 16-byte vector (reduces to lanes @0..7@)
  -> Word8X16# -- ^ @b@ — second 16-byte vector (reduces to lanes @8..15@)
  -> Word8X16#
pairOr# a b =
  -- Emulates AArch64 `ADDP` (pairwise horizontal combine) via `UZP1` (even lanes)
  -- and `UZP2` (odd lanes), then bitwise OR.
  -- Example (4-byte view): a = [a0,a1,a2,a3], b = [b0,b1,b2,b3]
  --   even = [a0, a2, b0, b2]
  --   odd  = [a1, a3, b1, b3]
  --   OR   = [a0|a1, a2|a3, b0|b1, b2|b3]
  orWord8X16#
    (shuffleWord8X16# a b (# 0#,2#,4#,6#,8#,10#,12#,14#, 16#,18#,20#,22#,24#,26#,28#,30# #))
    (shuffleWord8X16# a b (# 1#,3#,5#,7#,9#,11#,13#,15#, 17#,19#,21#,23#,25#,27#,29#,31# #))

-- | First two stages of 64-byte movemask reduction: weight four 16-byte
-- @0x00@\/@0xFF@ match masks with @vBitMask = bitMask16# (# #)@ and reduce
-- 64 byte lanes down to 16 half-byte-ORed lanes ready for 'finishPairMasks#'
-- or 'finishSingleMask#'.
--
-- __Preconditions:__
--
-- * \(\mathrm{vBitMask} = \mathrm{bitMask16\#}\;(\#\, \#)\)
-- * Every byte lane of \(m_0, m_1, m_2, m_3\) is in \(\{\mathrm{0x00}, \mathrm{0xFF}\}\).
{-# INLINE reduce4to16# #-}
reduce4to16#
  :: Word8X16# -- ^ @vBitMask@ — bit-weight vector (@bitMask16# (# #)@)
  -> Word8X16# -- ^ @m0@ — match mask for bytes @0..15@
  -> Word8X16# -- ^ @m1@ — match mask for bytes @16..31@
  -> Word8X16# -- ^ @m2@ — match mask for bytes @32..47@
  -> Word8X16# -- ^ @m3@ — match mask for bytes @48..63@
  -> Word8X16#
reduce4to16# vBitMask m0 m1 m2 m3 =
  -- 64-byte movemask reduction in 3 stages (2 stages here, 1 in finishPairMasks#):
  -- Each lane i in [0..15] is masked by bit (i `mod` 8): [0x01,0x02,...,0x80, 0x01,...,0x80].
  -- Because adjacent lanes occupy disjoint bit positions, pairwise OR merges bits with zero loss:
  --   b0..b3 (64 lanes): each byte holds 1 bit  ([0..7] repeated 8x)
  --   p0, p1 (32 lanes): each byte holds 2 bits (0|1, 2|3, 4|5, 6|7)
  --   result (16 lanes): each byte holds 4 bits (0..3 in even lanes, 4..7 in odd lanes)
  -- One final `pairOr# qA qB` merges each even/odd nibble into a full 8-bit byte,
  -- yielding 8 bytes (64 bits) for class A in lanes 0..7 and class B in lanes 8..15!
  let !b0 = andWord8X16# m0 vBitMask
      !b1 = andWord8X16# m1 vBitMask
      !b2 = andWord8X16# m2 vBitMask
      !b3 = andWord8X16# m3 vBitMask
      !p0 = pairOr# b0 b1
      !p1 = pairOr# b2 b3
  in pairOr# p0 p1

-- | Final movemask reduction stage for a pair of independent 64-byte classes
-- @(qA, qB)@ produced by 'reduce4to16#', returning @(# maskA, maskB #)@ in a
-- single 'pairOr#' + unpack.
--
-- >>> let v = indexWord8ArrayAsWord8X16# (pbBytes houseBuf) 0#; vOne = splat16# 1##; z = splat16# 0##; vBM = bitMask16# (# #); qLf = reduce4to16# vBM (eqByte16# vOne 0x0A## v) z z z; qEx = reduce4to16# vBM (eqByte16# vOne 0x21## v) z z z in case finishPairMasks# qLf qEx of (# mLf, mEx #) -> (W64# mLf, W64# mEx)
-- (64,32768)
{-# INLINE finishPairMasks# #-}
finishPairMasks#
  :: Word8X16# -- ^ @qA@ — reduced 16-lane vector for class A
  -> Word8X16# -- ^ @qB@ — reduced 16-lane vector for class B
  -> (# Word64#, Word64# #)
finishPairMasks# qA qB =
  let !combined = pairOr# qA qB
  in unpackWord64X2# (unsafeCoerce# combined :: Word64X2#)

-- | Final movemask reduction stage for a single 64-byte class @q@ produced by
-- 'reduce4to16#'.
--
-- >>> let v = indexWord8ArrayAsWord8X16# (pbBytes houseBuf) 0#; vOne = splat16# 1##; z = splat16# 0## in W64# (finishSingleMask# (reduce4to16# (bitMask16# (# #)) (eqByte16# vOne 0x0A## v) z z z))
-- 64
{-# INLINE finishSingleMask# #-}
finishSingleMask#
  :: Word8X16# -- ^ @q@ — reduced 16-lane vector from 'reduce4to16#'
  -> Word64#
finishSingleMask# q =
  let !combined = pairOr# q q
      !(# lo, _ #) = unpackWord64X2# (unsafeCoerce# combined :: Word64X2#)
  in lo

-- | Fast ASCII check across four 16-byte vectors (64 bytes).
--
-- Returns \(0\) iff all 64 bytes have bit 7 clear (pure ASCII \(0x00..0x7F\)),
-- and a non-zero 'Word64#' otherwise. Unpacks before masking with
-- @0x8080808080808080@ to save a live SIMD vector register in tight loops.
--
-- >>> let v = indexWord8ArrayAsWord8X16# (pbBytes houseBuf) 0# in W64# (anyHighBit4x16# v v v v)
-- 0
{-# INLINE anyHighBit4x16# #-}
anyHighBit4x16#
  :: Word8X16# -- ^ @c0@ — bytes @0..15@
  -> Word8X16# -- ^ @c1@ — bytes @16..31@
  -> Word8X16# -- ^ @c2@ — bytes @32..47@
  -> Word8X16# -- ^ @c3@ — bytes @48..63@
  -> Word64#
anyHighBit4x16# c0 c1 c2 c3 =
  let !orAll = orWord8X16# (orWord8X16# c0 c1) (orWord8X16# c2 c3)
      !(# lo, hi #) = unpackWord64X2# (unsafeCoerce# orAll :: Word64X2#)
  in and64# (or64# lo hi) (w64# 0x8080808080808080)

-- | Unpack a 16-byte vector mask into little-endian @(# lo64, hi64 #)@.
{-# INLINE unpackMask16# #-}
unpackMask16# :: Word8X16# -> (# Word64#, Word64# #)
unpackMask16# v = unpackWord64X2# (unsafeCoerce# v :: Word64X2#)

-- | Return 'True' iff any byte lane of @maskV@ is non-zero.
--
-- >>> let v = indexWord8ArrayAsWord8X16# (pbBytes houseBuf) 0# in anyMatch16# (eqByte16# (splat16# 1##) 0x3F## v)
-- False
{-# INLINE anyMatch16# #-}
anyMatch16#
  :: Word8X16# -- ^ @maskV@ — 16-byte match mask (@0x00@ or @0xFF@ per lane)
  -> Bool
anyMatch16# maskV =
  let !(# lo, hi #) = unpackMask16# maskV
  in isTrue# (neWord64# (or64# lo hi) (wordToWord64# 0##))

-- | Return the byte lane index (\(0 \dots 15\)) of the first non-zero byte in
-- @maskV@ (where matched lanes are @0xFF@ and non-matched lanes are @0x00@),
-- or \(16\) if all 16 lanes are zero.
--
-- Checks @or64# lo hi == 0@ first so the common all-clean path takes a single
-- branch (@ORR@ + @CBZ@).
--
-- >>> let v = indexWord8ArrayAsWord8X16# (pbBytes houseBuf) 0# in I# (firstMatchIndex16# (eqByte16# (splat16# 1##) 0x72## v))
-- 3
-- >>> let v = indexWord8ArrayAsWord8X16# (pbBytes houseBuf) 0# in I# (firstMatchIndex16# (eqByte16# (splat16# 1##) 0x3F## v))
-- 16
{-# INLINE firstMatchIndex16# #-}
firstMatchIndex16#
  :: Word8X16# -- ^ @maskV@ — 16-byte match mask (@0x00@ or @0xFF@ per lane)
  -> Int#
firstMatchIndex16# maskV =
  let !(# lo, hi #) = unpackMask16# maskV
  -- On little-endian, lane k in [0..7] occupies bits [8k .. 8k+7] of `lo` (all 0xFF on match),
  -- and lane 8+k occupies bits [8k .. 8k+7] of `hi`.
  -- So `ctz64# lo` is 8*k for the lowest matched lane k, and `>> 3` divides by 8 -> k!
  -- Example: match at lane 3 -> lo has 0xFF at bits 24..31 -> ctz(lo) = 24 -> 24 >> 3 = 3.
  in if isTrue# (eqWord64# (or64# lo hi) (wordToWord64# 0##))
       then 16#
       else if isTrue# (neWord64# lo (wordToWord64# 0##))
         then word2Int# (ctz64# lo) `uncheckedIShiftRL#` 3#
         else 8# +# (word2Int# (ctz64# hi) `uncheckedIShiftRL#` 3#)
