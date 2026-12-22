-- | SWAR-only stubs for "Bench.Vec16" when built with @-f-simd@.
module Bench.Vec16
  ( benchScanVec16
  , benchFirstMatchVec16
  , benchUtf8Vec16
  ) where

import Data.Talos.Simd.Buffer (PaddedBuffer)
import Data.Word (Word64, Word8)

benchScanVec16 :: Word8 -> Word8 -> PaddedBuffer -> Word64
benchScanVec16 _ _ _ = 0

benchFirstMatchVec16 :: Word8 -> Word8 -> Word8 -> Word8 -> PaddedBuffer -> Int
benchFirstMatchVec16 _ _ _ _ _ = 0

benchUtf8Vec16 :: PaddedBuffer -> Bool
benchUtf8Vec16 _ = False
