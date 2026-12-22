-- | SWAR-only stub for "Data.Talos.Simd.Vec16", selected by Cabal when built
-- with @-f-simd@ (e.g. for GHCi bytecode execution, HLS on GHC 9.x, or
-- non-SIMD builds). Contains zero @Word8X16#@ references and zero @-XCPP@.
--
-- Consumers built with @-f-simd@ should route through "Data.Talos.Simd.Swar"
-- and check 'simdAvailable'.
module Data.Talos.Simd.Vec16
  ( simdAvailable
  ) where

-- | 'False' when built with @-f-simd@ (native 128-bit SIMD primops disabled).
simdAvailable :: Bool
simdAvailable = False
