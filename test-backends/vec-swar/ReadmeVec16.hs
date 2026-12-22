-- | SWAR-only stub for @ReadmeVec16@ when built with @-f-simd@.
module ReadmeVec16
  ( verifyReadmeVec16
  ) where

import Control.Monad (unless)
import Data.Talos.Simd.Vec16 (simdAvailable)
import System.Exit (exitFailure)

verifyReadmeVec16 :: IO ()
verifyReadmeVec16 =
  unless (not simdAvailable) exitFailure
