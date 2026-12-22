module Main where

import Test.Oracle.BitLogic (bitLogicOracleTests)
import Test.Oracle.Buffer (bufferOracleTests)
import Test.Oracle.Bytes (bytesOracleTests)
import Test.Oracle.Decimal (decimalOracleTests)
import Test.Oracle.EiselLemire (eiselLemireOracleTests)
import Test.Oracle.Ryu (ryuOracleTests)
import Test.Oracle.Swar (swarOracleTests)
import Test.Oracle.Utf8 (utf8OracleTests)
import Test.Oracle.Vec16 (vec16OracleTests)
import Test.Tasty (defaultMain, testGroup)

main :: IO ()
main = defaultMain $ testGroup "talos-simd"
  [ vec16OracleTests
  , swarOracleTests
  , bitLogicOracleTests
  , utf8OracleTests
  , bufferOracleTests
  , bytesOracleTests
  , eiselLemireOracleTests
  , ryuOracleTests
  , decimalOracleTests
  ]
