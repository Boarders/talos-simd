{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE UnboxedTuples #-}

-- | Compiled check of the README's @Vec16@ @classifyBlock64#@ snippet (+simd).
module ReadmeVec16
  ( verifyReadmeVec16
  ) where

import Control.Monad (unless)
import Data.Talos.Simd.Buffer (PaddedBuffer(..), fromByteString)
import Data.Talos.Simd.Vec16
import qualified Data.ByteString.Char8 as BS8
import GHC.Exts
import GHC.Word (Word64(..))
import System.Exit (exitFailure)

classifyBlock64# :: ByteArray# -> Int# -> (# Word64#, Word64#, Word64# #)
classifyBlock64# ba off =
  let !vOne   = splat16# 1##        -- [0x01, 0x01, ..., 0x01] (16 lanes, for eqVec16#)
      !vBM    = bitMask16# (# #)    -- [0x01, 0x02, ..., 0x80, 0x01, ..., 0x80] (bit weights)
      !vComma = splat16# 0x2C##     -- [0x2C, 0x2C, ..., 0x2C] (',' in all 16 lanes)
      !vLf    = splat16# 0x0A##     -- [0x0A, 0x0A, ..., 0x0A] ('\n' in all 16 lanes)
      !c0 = indexWord8ArrayAsWord8X16# ba off          -- bytes [off+0  .. off+15]
      !c1 = indexWord8ArrayAsWord8X16# ba (off +# 16#) -- bytes [off+16 .. off+31]
      !c2 = indexWord8ArrayAsWord8X16# ba (off +# 32#) -- bytes [off+32 .. off+47]
      !c3 = indexWord8ArrayAsWord8X16# ba (off +# 48#) -- bytes [off+48 .. off+63]
      -- eqVec16# yields 0xFF on match / 0x00 otherwise. Masking by vBM gives each lane
      -- its own bit (0x01..0x80), and two pairwise-OR rounds shrink 64 lanes into 16:
      -- bytes 0..3 -> bits 0..3 in lane 0, bytes 4..7 -> bits 4..7 in lane 1, etc.
      !qComma = reduce4to16# vBM
                  (eqVec16# vOne vComma c0) (eqVec16# vOne vComma c1)
                  (eqVec16# vOne vComma c2) (eqVec16# vOne vComma c3)
      -- Same 64-byte -> 16-lane reduction for '\n':
      !qLf    = reduce4to16# vBM
                  (eqVec16# vOne vLf c0) (eqVec16# vOne vLf c1)
                  (eqVec16# vOne vLf c2) (eqVec16# vOne vLf c3)
      -- One final pairwise-OR merges each (bits 0..3, bits 4..7) lane pair into a full
      -- byte, yielding both 64-bit masks at once (bit i = 1 iff byte off+i matched):
      !(# commaMask, lfMask #) = finishPairMasks# qComma qLf
      -- Bitwise OR of all 64 bytes masked with 0x80..80 (0 iff all 64 bytes <= 0x7F):
      !hiBits = anyHighBit4x16# c0 c1 c2 c3
  in (# commaMask, lfMask, hiBits #)

verifyReadmeVec16 :: IO ()
verifyReadmeVec16 = do
  let pb = fromByteString (BS8.pack "monad,id\n")
      !(# cM, lM, hi #) = classifyBlock64# (pbBytes pb) 0#
  unless (W64# cM == 32 && W64# lM == 256 && W64# hi == 0) $ do
    putStrLn ("ReadmeVec16 mismatch: " ++ show (W64# cM, W64# lM, W64# hi))
    exitFailure
