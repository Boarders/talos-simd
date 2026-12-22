{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE UnboxedTuples #-}

-- | Executable verification suite for every code snippet in @README.md@.
--
-- Runs as @cabal test talos-simd-readme-examples@ (and in CI) to guarantee:
--
-- 1. Every runnable README example compiles against the current API and
--    produces the documented output.
-- 2. Every fenced @\`\`\`haskell@ block in @README.md@ stays verbatim in sync
--    with these compiled test modules (so editing @README.md@ without updating
--    the test immediately fails CI).
module Main where

import Control.Monad (forM_, unless, when)
import qualified Data.ByteString.Builder as BSB
import qualified Data.ByteString.Lazy as LBS
import Data.Char (isSpace)
import Data.List (isPrefixOf)
import Data.Talos.Simd
import GHC.Exts (Int(..), and64#, indexWord64Array#, not64#)
import GHC.Word (Word64(..))
import ReadmeVec16 (verifyReadmeVec16)
import System.Directory (doesFileExist)
import System.Exit (exitFailure)

--------------------------------------------------------------------------------
-- Verbatim README.md code snippets (type-checked & verified for sync)
--------------------------------------------------------------------------------

quickStart :: IO ()
quickStart = do
  let pb = fromByteString "Ash Tree Lane: five-and-a-half-minute hallway"
  print (bufferLength pb, pbPadded pb)
  -- (45,64)

  print (validateUtf8BS "K\xC3\xB6nigsberg (1781)")
  -- True

  print (computeDoubleEL 55 (-1) False)
  -- Just 5.5

  print (formatDoubleRyu 5.5)
  -- "5.5"

  print (BSB.toLazyByteString (encodeInt64Builder (-315)))
  -- "-315"

bufferAndSliceExample :: IO ()
bufferAndSliceExample = do
  let pb  = fromByteStringPair "Yoneda: " "Nat(Hom(A,-), F) ~= F(A)"
      nat = fromByteString "Nat"
  print (eqRawSliceAddr# (pbBytes pb) 0# 6# "Yoneda"# 6#)
  -- True
  print (hasPrefixSliceByteArray# (pbBytes pb) 8# 24# (pbBytes nat) 3#)
  -- True
  print (sliceToByteString pb 8 20)
  -- "Nat(Hom(A,-)"

swarFirstComma :: Int
swarFirstComma =
  let pb = fromByteString "monad,id"                 -- bytes [6D,6F,6E,61,64,2C,69,64]
      w  = indexWord64Array# (pbBytes pb) 0#         -- little-endian 0x64692C64616E6F6D
  -- splat64# 0x2C##   = 0x2C2C2C2C2C2C2C2C (',' broadcast to all 8 lanes)
  -- eqByte8# w ...    = 0x0000800000000000 (0x80 at lane 5 -> bit 47 = 8*5 + 7)
  -- firstMatchIndex8# = ctz64# >> 3 = 47 >> 3 = 5
  in I# (firstMatchIndex8# (eqByte8# w (splat64# 0x2C##)))
-- 5

-- Find the true string span of a quoted string containing escaped backslashes and quotes:
scanQuotedString :: (Word64, Word64, Int)
scanQuotedString =
  -- Bytes 0..7:      "  a  \  \  \  "  b  "
  let pb      = fromByteString "\"a\\\\\\\"b\""
      w       = indexWord64Array# (pbBytes pb) 0#
      slashes = packMSB8# (eqByte8# w (splat64# 0x5C##)) -- 0 0 1 1 1 0 0 0  ('\' at 2, 3, 4)
      quotes  = packMSB8# (eqByte8# w (splat64# 0x22##)) -- 1 0 0 0 0 1 0 1  ('"' at 0, 5, 7)
  in case escapeStep# slashes (w64# 0) of
       (# esc, _ #) ->                                   -- 0 0 0 1 0 1 0 0  (bytes 3 & 5 escaped)
         let realQuotes = and64# quotes (not64# esc)     -- 1 0 0 0 0 0 0 1  (only outer quotes 0 & 7)
             inString   = prefixXor# realQuotes          -- 1 1 1 1 1 1 1 0  (inside string: 0..6 = 127)
             utf8Err    = validateUtf8Range# (pbBytes pb) 0# 8#
         in (W64# esc, W64# inString, I# utf8Err)
-- (40,127,-1)

numericExample :: (Maybe Double, LBS.ByteString, LBS.ByteString)
numericExample =
  let parsed = computeDoubleEL 45071389933763895 (-1) False
      nullB  = encodeStaticAddr# "null"# 4#
      jsonNaN = BSB.toLazyByteString (encodeDoubleBuilderWith nullB nullB nullB (0.0 / 0.0))
      ieeeRow = BSB.toLazyByteString
        (encodeInt64Builder 1781 <> BSB.char7 ',' <> encodeDoubleBuilder 5.5)
  in (parsed, jsonNaN, ieeeRow)
-- (Just 4.50713899337639e15,"null","1781,5.5")

--------------------------------------------------------------------------------
-- README.md fenced haskell block sync checker
--------------------------------------------------------------------------------

data CodeBlock = CodeBlock
  { cbIndex :: !Int
  , cbLine  :: !Int
  , cbLines :: ![String]
  }

extractHaskellBlocks :: String -> [CodeBlock]
extractHaskellBlocks = go 1 1 Nothing . lines
  where
    go _ _ _ [] = []
    go lineNo idx Nothing (l:ls)
      | dropWhile isSpace l == "```haskell" =
          go (lineNo + 1) idx (Just (lineNo, [])) ls
      | otherwise =
          go (lineNo + 1) idx Nothing ls
    go lineNo idx (Just (startLine, acc)) (l:ls)
      | dropWhile isSpace l == "```" =
          CodeBlock idx startLine (reverse acc)
            : go (lineNo + 1) (idx + 1) Nothing ls
      | otherwise =
          go (lineNo + 1) idx (Just (startLine, l : acc)) ls

stripInlineComment :: String -> String
stripInlineComment = go False
  where
    go _ [] = []
    go False ('-':'-':_) = []
    go False ('"':cs)    = '"' : go True cs
    go True ('\\':c:cs)  = '\\' : c : go True cs
    go True ('"':cs)     = '"' : go False cs
    go inStr (c:cs)      = c : go inStr cs

normalizeLine :: String -> String
normalizeLine = unwords . words . stripInlineComment

isCodeLine :: String -> Bool
isCodeLine s =
  let n = normalizeLine s
  in not (null n)
     && not ("{-#" `isPrefixOf` n)
     && not ("import " `isPrefixOf` n)

isContiguousSubseq :: Eq a => [a] -> [a] -> Bool
isContiguousSubseq [] _ = True
isContiguousSubseq _ [] = False
isContiguousSubseq needle hs@(_:rest)
  | needle `isPrefixOf` hs = True
  | otherwise              = isContiguousSubseq needle rest

verifyReadmeSync :: IO ()
verifyReadmeSync = do
  hasReadme <- doesFileExist "README.md"
  hasMain   <- doesFileExist "test/ReadmeExamples.hs"
  hasVec16  <- doesFileExist "test-backends/vec-simd/ReadmeVec16.hs"
  if not (hasReadme && hasMain && hasVec16)
    then putStrLn "Skipping README.md markdown sync check (running outside repo root)."
    else do
      readmeTxt <- readFile "README.md"
      mainTxt   <- readFile "test/ReadmeExamples.hs"
      vec16Txt  <- readFile "test-backends/vec-simd/ReadmeVec16.hs"
      let blocks = extractHaskellBlocks readmeTxt
          compiledSources =
            [ map normalizeLine (filter isCodeLine (lines mainTxt))
            , map normalizeLine (filter isCodeLine (lines vec16Txt))
            ]
      when (null blocks) $ do
        putStrLn "README SYNC CHECK FAILED: found 0 ```haskell blocks in README.md."
        exitFailure
      forM_ blocks $ \blk -> do
        let codeLines = map normalizeLine (filter isCodeLine (cbLines blk))
            matched   = any (isContiguousSubseq codeLines) compiledSources
        unless matched $ do
          putStrLn $ "README SYNC FAILED (block #" ++ show (cbIndex blk)
            ++ " at README.md:" ++ show (cbLine blk) ++ "):"
          putStrLn "  Normalized code lines not found verbatim in test/ReadmeExamples.hs or test-backends/vec-simd/ReadmeVec16.hs:"
          mapM_ (\l -> putStrLn ("    " ++ l)) codeLines
          exitFailure
      putStrLn $ "Verified sync for all " ++ show (length blocks) ++ " fenced ```haskell blocks in README.md."

--------------------------------------------------------------------------------
-- Assertions
--------------------------------------------------------------------------------

assertEq :: (Eq a, Show a) => String -> a -> a -> IO ()
assertEq label expected actual =
  unless (expected == actual) $ do
    putStrLn ("README example mismatch [" ++ label ++ "]: expected " ++ show expected ++ ", got " ++ show actual)
    exitFailure

main :: IO ()
main = do
  -- 0. Verify every ```haskell block in README.md stays verbatim in sync
  verifyReadmeSync

  -- 1. QuickStart
  let pb = fromByteString "Ash Tree Lane: five-and-a-half-minute hallway"
  assertEq "QuickStart len/padded" (45, 64) (bufferLength pb, pbPadded pb)
  assertEq "QuickStart utf8" True (validateUtf8BS "K\xC3\xB6nigsberg (1781)")
  assertEq "QuickStart EL" (Just 5.5) (computeDoubleEL 55 (-1) False)
  assertEq "QuickStart Ryu" "5.5" (formatDoubleRyu 5.5)
  assertEq "QuickStart Int64" "-315" (BSB.toLazyByteString (encodeInt64Builder (-315)))
  quickStart

  -- 2. Buffer & Bytes
  let pb2 = fromByteStringPair "Yoneda: " "Nat(Hom(A,-), F) ~= F(A)"
      nat = fromByteString "Nat"
  assertEq "Bytes eqRawSliceAddr#" True (eqRawSliceAddr# (pbBytes pb2) 0# 6# "Yoneda"# 6#)
  assertEq "Bytes hasPrefixSliceByteArray#" True (hasPrefixSliceByteArray# (pbBytes pb2) 8# 24# (pbBytes nat) 3#)
  assertEq "Buffer sliceToByteString" "Nat(Hom(A,-)" (sliceToByteString pb2 8 20)
  bufferAndSliceExample

  -- 3. Vec16 (+simd) / stub (-f-simd)
  verifyReadmeVec16

  -- 4. SWAR
  assertEq "SWAR firstMatchIndex8#" 5 swarFirstComma

  -- 5. BitLogic & UTF-8
  assertEq "BitLogic & UTF-8" (40, 127, -1) scanQuotedString

  -- 6. Numeric (Eisel-Lemire, Ryu, Decimal)
  assertEq "Numeric" (Just 4.50713899337639e15, "null", "1781,5.5" :: LBS.ByteString) numericExample

  putStrLn "All talos-simd README examples compiled, synced, and passed!"
