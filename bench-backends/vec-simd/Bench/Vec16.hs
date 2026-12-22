{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE UnboxedTuples #-}

-- | 128-bit SIMD ('Vec16') microbenchmark kernels (active under @+simd@).
module Bench.Vec16
  ( benchScanVec16
  , benchFirstMatchVec16
  , benchUtf8Vec16
  ) where

import Data.Talos.Simd.BitLogic (w64#)
import Data.Talos.Simd.Buffer (PaddedBuffer(..))
import Data.Talos.Simd.Utf8
  ( pattern Utf8Accept#
  , pattern Utf8Reject#
  , validateUtf8Block64#
  )
import Data.Talos.Simd.Vec16
  ( anyHighBit4x16#
  , bitMask16#
  , eqVec16#
  , finishPairMasks#
  , firstMatchIndex16#
  , reduce4to16#
  , splat16#
  , splat16W8#
  , zeroToMask16#
  )
import GHC.Exts
import GHC.Prim (minWord8X16#, xorWord8X16#)
import GHC.Word (Word64(..), Word8(..))

-- | Classify a 'PaddedBuffer' 64 bytes at a time using 128-bit SIMD
-- ('eqVec16#', 'reduce4to16#', 'finishPairMasks#', 'anyHighBit4x16#'),
-- accumulating an XOR checksum of all produced 64-bit masks.
{-# NOINLINE benchScanVec16 #-}
benchScanVec16 :: Word8 -> Word8 -> PaddedBuffer -> Word64
benchScanVec16 bA bB (PaddedBuffer ba _ (I# paddedLen#)) =
  let !vOne = splat16# 1##
      !vBM  = bitMask16# (# #)
      !vA   = splat16W8# bA
      !vB   = splat16W8# bB
      go off acc
        | isTrue# (off >=# paddedLen#) = W64# acc
        | otherwise =
            let !c0 = indexWord8ArrayAsWord8X16# ba off
                !c1 = indexWord8ArrayAsWord8X16# ba (off +# 16#)
                !c2 = indexWord8ArrayAsWord8X16# ba (off +# 32#)
                !c3 = indexWord8ArrayAsWord8X16# ba (off +# 48#)
                !qA = reduce4to16# vBM
                        (eqVec16# vOne vA c0) (eqVec16# vOne vA c1)
                        (eqVec16# vOne vA c2) (eqVec16# vOne vA c3)
                !qB = reduce4to16# vBM
                        (eqVec16# vOne vB c0) (eqVec16# vOne vB c1)
                        (eqVec16# vOne vB c2) (eqVec16# vOne vB c3)
                !(# mA, mB #) = finishPairMasks# qA qB
                !hi = anyHighBit4x16# c0 c1 c2 c3
            in go (off +# 64#) (xor64# acc (xor64# mA (xor64# mB hi)))
  in go 0# (wordToWord64# 0##)

-- | Scan a 'PaddedBuffer' 16 bytes at a time for any of 4 target bytes
-- @(b0, b1, b2, b3)@ using 'zeroToMask16#' + 'firstMatchIndex16#',
-- returning the sum of all matched byte offsets.
{-# NOINLINE benchFirstMatchVec16 #-}
benchFirstMatchVec16 :: Word8 -> Word8 -> Word8 -> Word8 -> PaddedBuffer -> Int
benchFirstMatchVec16 b0 b1 b2 b3 (PaddedBuffer ba (I# rawLen#) _) =
  let !vOne = splat16# 1##
      !v0   = splat16W8# b0
      !v1   = splat16W8# b1
      !v2   = splat16W8# b2
      !v3   = splat16W8# b3
      !(W8# w0#) = b0
      !(W8# w1#) = b1
      !(W8# w2#) = b2
      !(W8# w3#) = b3
      !i0# = word2Int# (word8ToWord# w0#)
      !i1# = word2Int# (word8ToWord# w1#)
      !i2# = word2Int# (word8ToWord# w2#)
      !i3# = word2Int# (word8ToWord# w3#)

      goVec p acc
        | isTrue# (p +# 16# ># rawLen#) = goTail p acc
        | otherwise =
            let !v     = indexWord8ArrayAsWord8X16# ba p
                !m01   = minWord8X16# (xorWord8X16# v v0) (xorWord8X16# v v1)
                !m23   = minWord8X16# (xorWord8X16# v v2) (xorWord8X16# v v3)
                !maskV = zeroToMask16# vOne (minWord8X16# m01 m23)
                !idx#  = firstMatchIndex16# maskV
            in if isTrue# (idx# ==# 16#)
                 then goVec (p +# 16#) acc
                 else goVec (p +# idx# +# 1#) (acc +# p +# idx#)

      goTail p acc
        | isTrue# (p >=# rawLen#) = I# acc
        | otherwise =
            let !b = word2Int# (word8ToWord# (indexWord8Array# ba p))
                !acc' = if isTrue# (b ==# i0#) || isTrue# (b ==# i1#)
                           || isTrue# (b ==# i2#) || isTrue# (b ==# i3#)
                          then acc +# p
                          else acc
            in goTail (p +# 1#) acc'
  in goVec 0# 0#

-- | Validate UTF-8 across a 'PaddedBuffer' using the 64-byte SIMD ASCII
-- fast-path ('anyHighBit4x16#') + 'validateUtf8Block64#' fallback.
{-# NOINLINE benchUtf8Vec16 #-}
benchUtf8Vec16 :: PaddedBuffer -> Bool
benchUtf8Vec16 (PaddedBuffer ba _ (I# paddedLen#)) = go 0# Utf8Accept#
  where
    go off st
      | isTrue# (off >=# paddedLen#) = isTrue# (st ==# Utf8Accept#)
      | otherwise =
          let !c0 = indexWord8ArrayAsWord8X16# ba off
              !c1 = indexWord8ArrayAsWord8X16# ba (off +# 16#)
              !c2 = indexWord8ArrayAsWord8X16# ba (off +# 32#)
              !c3 = indexWord8ArrayAsWord8X16# ba (off +# 48#)
              !hi = anyHighBit4x16# c0 c1 c2 c3
              !st' = case eqWord64# hi (w64# 0) of
                1# -> if isTrue# (st ==# Utf8Accept#) then Utf8Accept# else Utf8Reject#
                _  -> validateUtf8Block64# ba off st
          in go (off +# 64#) st'
