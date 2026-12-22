-- | SWAR-only test adapter for "Data.Talos.Simd.Vec16" when built with
-- @-f-simd@ (verifies 'simdAvailable' is 'False' with zero @Word8X16#@
-- references).
module Test.Oracle.Vec16
  ( vec16OracleTests
  ) where

import Data.Talos.Simd.Vec16 (simdAvailable)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (assertEqual, testCase)

vec16OracleTests :: TestTree
vec16OracleTests = testGroup "Vec16 (-f-simd SWAR-only build)"
  [ testCase "simdAvailable is False under -f-simd" $
      assertEqual "simdAvailable" False simdAvailable
  ]
