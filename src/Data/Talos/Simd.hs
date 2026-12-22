-- | Top-level entry-point for @talos-simd@: format-agnostic, pure-Haskell
-- (zero-FFI, zero-@-XCPP@) SIMD, SWAR, bit-parallel, UTF-8, buffer, and
-- IEEE-754 numeric primitives for 64-bit little-endian targets (x86_64,
-- AArch64) on GHC >= 10.0.
--
-- Re-exports all backend-independent modules alongside 'simdAvailable'.
-- Callers using 128-bit @Word8X16#@ primops directly should import
-- "Data.Talos.Simd.Vec16" inside their @+simd@-gated backend modules so
-- SWAR-only (@-f-simd@) and GHCi bytecode builds remain free of @Word8X16#@
-- references.
module Data.Talos.Simd
  ( -- * Backend capability
    simdAvailable
    -- * Aligned padded buffers
  , module Data.Talos.Simd.Buffer
    -- * Bit-parallel 64-bit primitives
  , module Data.Talos.Simd.BitLogic
    -- * RFC 3629 UTF-8 validation & encoding
  , module Data.Talos.Simd.Utf8
    -- * Portable 64-bit SWAR primitives
  , module Data.Talos.Simd.Swar
    -- * Low-level ByteArray# slice helpers
  , module Data.Talos.Simd.Bytes
    -- * Exact IEEE-754 binary64 & fast decimal
  , module Data.Talos.Simd.Number.EiselLemire
  , module Data.Talos.Simd.Number.Ryu
  , module Data.Talos.Simd.Number.Decimal
  ) where

import Data.Talos.Simd.BitLogic
import Data.Talos.Simd.Buffer
import Data.Talos.Simd.Bytes
import Data.Talos.Simd.Number.Decimal
import Data.Talos.Simd.Number.EiselLemire
import Data.Talos.Simd.Number.Ryu
import Data.Talos.Simd.Swar
import Data.Talos.Simd.Utf8
import Data.Talos.Simd.Vec16 (simdAvailable)
