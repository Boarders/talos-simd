{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE UnboxedTuples #-}

-- | Fast zero-allocation decimal integer, floating-point, and
-- static literal 'BSB.Builder' encoders backed by @.rodata@ lookup tables and
-- a pure-Haskell implementation of Ryu ("Data.Talos.Simd.Number.Ryu").
--
-- __Target platform:__ 64-bit little-endian (@x86_64@, @AArch64@).
module Data.Talos.Simd.Number.Decimal
  ( digitPairByte#
  , hexDigitByte#
  , word64Digits
  , writeWord64Digits
  , writeWord64Auto
  , writeWord64Auto#
  , writeInt64Auto
  , writeInt64Auto#
  , word64DecPrim
  , int64DecPrim
  , finiteDoubleRyuPrim
  , encodeWord64Builder
  , encodeInt64Builder
  , isNonFiniteDouble#
  , encodeDoubleBuilder
  , encodeDoubleBuilderWith
  , encodeFloatBuilder
  , encodeFloatBuilderWith
  , encodeStaticAddr#
  ) where

import qualified Data.ByteString.Builder as BSB
import qualified Data.ByteString.Builder.Prim as BP
import qualified Data.ByteString.Builder.Prim.Internal as BPI
import Data.Talos.Simd.Bytes (encodeStaticAddr#)
import Data.Talos.Simd.Number.Ryu (writeDoubleRyu)
import Data.Word (Word8)
import GHC.Exts
import GHC.Int (Int64(..))
import GHC.IO (IO(..))
import GHC.Word (Word64(..))

-- $setup
-- >>> :set -XMagicHash -XOverloadedStrings
-- >>> import qualified Data.ByteString.Builder as BSB
-- >>> import Data.Talos.Simd.Number.Decimal
-- >>> import GHC.Exts (Double(..))

--------------------------------------------------------------------------------
-- Static lookup tables (zero CAF, .rodata Addr# literals)
--------------------------------------------------------------------------------

-- | 200-byte pair table @"000102...99"@ for 2-digits-at-a-time decimal
-- formatting.
--
-- __Preconditions:__
--
-- * \(0 \le \text{off} < 200\)
{-# INLINE digitPairByte# #-}
digitPairByte#
  :: Int# -- ^ @off@ — byte offset into the 200-byte @"00".."99"@ table
  -> Word8#
digitPairByte# off# =
  indexWord8OffAddr#
    "0001020304050607080910111213141516171819\
    \2021222324252627282930313233343536373839\
    \4041424344454647484950515253545556575859\
    \6061626364656667686970717273747576777879\
    \8081828384858687888990919293949596979899"# off#

-- | Lowercase hexadecimal digit table @"0123456789abcdef"@.
--
-- __Preconditions:__
--
-- * \(0 \le \text{off} < 16\)
{-# INLINE hexDigitByte# #-}
hexDigitByte#
  :: Int# -- ^ @off@ — nibble index (\(0 \le \text{off} < 16\))
  -> Word8#
hexDigitByte# off# = indexWord8OffAddr# "0123456789abcdef"# off#

--------------------------------------------------------------------------------
-- Fast 2-digits-at-a-time Int64 & Word64 decimal formatters
--------------------------------------------------------------------------------

-- | Count decimal digits of a 'Word64' (@1..20@) using minimal branches biased
-- toward small integers (@< 10^4@).
--
-- >>> map word64Digits [0, 7, 12, 315, 1781]
-- [1,1,2,3,4]
{-# INLINE word64Digits #-}
word64Digits :: Word64 -> Int
word64Digits !w
  | w < 10000 =
      if w < 100
        then if w < 10 then 1 else 2
        else if w < 1000 then 3 else 4
  | w < 100000000 =
      if w < 1000000
        then if w < 100000 then 5 else 6
        else if w < 10000000 then 7 else 8
  | w < 1000000000000 =
      if w < 10000000000
        then if w < 1000000000 then 9 else 10
        else if w < 100000000000 then 11 else 12
  | w < 10000000000000000 =
      if w < 100000000000000
        then if w < 10000000000000 then 13 else 14
        else if w < 1000000000000000 then 15 else 16
  | otherwise =
      if w < 1000000000000000000
        then if w < 100000000000000000 then 17 else 18
        else if w < 10000000000000000000 then 19 else 20

-- | Exact 64-bit unsigned division by 100 via 128-bit magic multiply (2 cycles, zero udiv).
{-# INLINE div100# #-}
div100# :: Word64# -> Word64#
div100# x# =
  -- Reciprocal magic multiply for unsigned division by 100 = 4 * 25 (zero `udiv`):
  --   floor(x / 100) = floor((x >> 2) / 25).
  -- Using magic M = ceil(2^66 / 25) = 0x28F5C28F5C28F5C3, the high 64 bits of
  -- (x >> 2) * M shifted right by 2 give floor((x >> 2) * M / 2^66) = floor(x / 100)
  -- exactly for every Word64.
  -- Example: x = 1781 -> x >> 2 = 445 -> (445 * 0x28F5C28F5C28F5C3) >> 66 = 17
  --          remainder = 1781 - 17 * 100 = 81 -> lookup "81" in digitPairByte#.
  case timesWord2# (word64ToWord# (uncheckedShiftRL64# x# 2#)) (word64ToWord# (wordToWord64# 0x28F5C28F5C28F5C3##)) of
    (# hi#, _ #) -> uncheckedShiftRL64# (wordToWord64# hi#) 2#

-- | Unboxed worker: write @w0#@ in decimal at @op#@ given exact digit count @len#@.
{-# INLINE writeWord64Digits# #-}
writeWord64Digits# :: Addr# -> Int# -> Word64# -> State# RealWorld -> (# State# RealWorld, Addr# #)
writeWord64Digits# op# len# w0# s0 =
  let !end# = plusAddr# op# len#
      !s1   = go end# w0# s0
  in (# s1, end# #)
  where
    go p# w# s
      | isTrue# (geWord64# w# (wordToWord64# 100##)) =
          let !q#   = div100# w#
              !r#   = word2Int# (word64ToWord# (subWord64# w# (timesWord64# q# (wordToWord64# 100##))))
              !off# = r# *# 2#
              !p2#  = plusAddr# p# -2#
              !s1   = writeWord8OffAddr# p2# 0# (digitPairByte# off#) s
              !s2   = writeWord8OffAddr# p2# 1# (digitPairByte# (off# +# 1#)) s1
          in go p2# q# s2
      | isTrue# (geWord64# w# (wordToWord64# 10##)) =
          let !off# = word2Int# (word64ToWord# w#) *# 2#
              !p2#  = plusAddr# p# -2#
              !s1   = writeWord8OffAddr# p2# 0# (digitPairByte# off#) s
          in writeWord8OffAddr# p2# 1# (digitPairByte# (off# +# 1#)) s1
      | otherwise =
          let !d# = 0x30# +# word2Int# (word64ToWord# w#)
          in writeWord8OffAddr# (plusAddr# p# -1#) 0# (wordToWord8# (int2Word# d#)) s

-- | Write @w@ in decimal at @op@ given its exact digit count @len@, returning
-- the end pointer @op + len@.
--
-- __Preconditions:__
--
-- * \(\text{len} = \text{word64Digits}\;w\)
-- * At least \(\text{len}\) writable bytes are available at @op@.
{-# INLINE writeWord64Digits #-}
writeWord64Digits
  :: Ptr Word8 -- ^ @op@ — destination buffer pointer
  -> Int       -- ^ @len@ — exact decimal digit count ('word64Digits' @w@)
  -> Word64    -- ^ @w@ — unsigned 64-bit integer to format
  -> IO (Ptr Word8)
writeWord64Digits (Ptr op#) (I# len#) (W64# w0#) = IO $ \s ->
  case writeWord64Digits# op# len# w0# s of
    (# s', end# #) -> (# s', Ptr end# #)

-- | Unboxed worker: write an unsigned 64-bit integer in decimal at @op#@,
-- returning the end @Addr#@ immediately past the last written digit.
--
-- __Preconditions:__
--
-- * At least \(20\) writable bytes are available at @op#@.
{-# NOINLINE writeWord64Auto# #-}
writeWord64Auto#
  :: Addr#  -- ^ @op#@ — destination buffer address
  -> Word64# -- ^ @w#@ — unsigned 64-bit integer to format
  -> State# RealWorld
  -> (# State# RealWorld, Addr# #)
writeWord64Auto# op# w# s =
  let !(I# len#) = word64Digits (W64# w#)
  in writeWord64Digits# op# len# w# s

-- | Unboxed worker: write a signed 64-bit integer in decimal at @op#@
-- (including @minBound@), returning the end @Addr#@ immediately past the last
-- written digit.
--
-- __Preconditions:__
--
-- * At least \(20\) writable bytes are available at @op#@.
{-# NOINLINE writeInt64Auto# #-}
writeInt64Auto#
  :: Addr# -- ^ @op#@ — destination buffer address
  -> Int64# -- ^ @n#@ — signed 64-bit integer to format
  -> State# RealWorld
  -> (# State# RealWorld, Addr# #)
writeInt64Auto# op# n# s
  | isTrue# (geInt64# n# (intToInt64# 0#)) =
      let !w# = int64ToWord64# n#
          !(I# len#) = word64Digits (W64# w#)
      in writeWord64Digits# op# len# w# s
  | otherwise =
      -- Unsigned two's-complement negation (0 - rawBits) safely handles minBound :: Int64
      -- (-2^63 = 0x8000000000000000) without signed overflow: 0 - 0x8000... = 0x8000... = 2^63!
      let !s1 = writeWord8OffAddr# op# 0# (wordToWord8# 0x2D##) s -- '-'
          !w# = subWord64# (wordToWord64# 0##) (int64ToWord64# n#)
          !(I# len#) = word64Digits (W64# w#)
      in writeWord64Digits# (plusAddr# op# 1#) len# w# s1

-- | Write an unsigned 64-bit integer in decimal at @op@, returning the end
-- pointer immediately past the last written digit.
--
-- __Preconditions:__
--
-- * At least \(20\) writable bytes are available at @op@.
{-# INLINE writeWord64Auto #-}
writeWord64Auto
  :: Ptr Word8 -- ^ @op@ — destination buffer pointer
  -> Word64    -- ^ @w@ — unsigned 64-bit integer to format
  -> IO (Ptr Word8)
writeWord64Auto (Ptr op#) (W64# w#) = IO $ \s ->
  case writeWord64Auto# op# w# s of
    (# s', end# #) -> (# s', Ptr end# #)

-- | Write a signed 64-bit integer in decimal at @op@ (including @minBound@),
-- returning the end pointer immediately past the last written digit.
--
-- __Preconditions:__
--
-- * At least \(20\) writable bytes are available at @op@.
{-# INLINE writeInt64Auto #-}
writeInt64Auto
  :: Ptr Word8 -- ^ @op@ — destination buffer pointer
  -> Int64     -- ^ @n@ — signed 64-bit integer to format
  -> IO (Ptr Word8)
writeInt64Auto (Ptr op#) (I64# n#) = IO $ \s ->
  case writeInt64Auto# op# n# s of
    (# s', end# #) -> (# s', Ptr end# #)

-- | Fusable 'BP.BoundedPrim' (bound \(20\) bytes) for unsigned 64-bit decimal
-- formatting. Compose with 'BP.>$<' and 'BP.>*<' for single-check multi-field
-- encoding.
{-# INLINE word64DecPrim #-}
word64DecPrim :: BP.BoundedPrim Word64
word64DecPrim = BPI.boundedPrim 20 (\w op -> writeWord64Auto op w)

-- | Fusable 'BP.BoundedPrim' (bound \(20\) bytes) for signed 64-bit decimal
-- formatting (including @minBound@).
{-# INLINE int64DecPrim #-}
int64DecPrim :: BP.BoundedPrim Int64
int64DecPrim = BPI.boundedPrim 20 (\n op -> writeInt64Auto op n)

-- | Fusable 'BP.BoundedPrim' (bound \(26\) bytes) for finite IEEE-754 'Double'
-- shortest-representation formatting via Ryu @d2s@.
--
-- __Preconditions:__
--
-- * \(d\) is finite (\(\neg(\text{isNaN}\;d) \land \neg(\text{isInfinite}\;d)\))
--
-- For arbitrary 'Double's including @NaN@ and infinities, use
-- 'encodeDoubleBuilder' or 'encodeDoubleBuilderWith'.
{-# INLINE finiteDoubleRyuPrim #-}
finiteDoubleRyuPrim :: BP.BoundedPrim Double
finiteDoubleRyuPrim = BPI.boundedPrim 26 (\d op -> writeDoubleRyu op d)

-- | Fast zero-allocation decimal 'BSB.Builder' for 'Word64'.
--
-- >>> BSB.toLazyByteString (encodeWord64Builder 1781)
-- "1781"
{-# INLINE encodeWord64Builder #-}
encodeWord64Builder :: Word64 -> BSB.Builder
encodeWord64Builder = BP.primBounded word64DecPrim

-- | Fast zero-allocation decimal 'BSB.Builder' for 'Int64' (including @minBound@).
--
-- >>> BSB.toLazyByteString (encodeInt64Builder (-315))
-- "-315"
-- >>> BSB.toLazyByteString (encodeInt64Builder minBound)
-- "-9223372036854775808"
{-# INLINE encodeInt64Builder #-}
encodeInt64Builder :: Int64 -> BSB.Builder
encodeInt64Builder = BP.primBounded int64DecPrim

--------------------------------------------------------------------------------
-- Fast IEEE-754 Double & Float builders
--------------------------------------------------------------------------------

-- | Branchless, zero-FFI check for IEEE-754 non-finite 'Double#' (@NaN@ or
-- @+/-Infinity@): all 11 exponent bits (@0x7FF0000000000000@) are set.
--
-- >>> isNonFiniteDouble# 5.5##
-- False
-- >>> let !(D# inf#) = 1.0 / 0.0 in isNonFiniteDouble# inf#
-- True
{-# INLINE isNonFiniteDouble# #-}
isNonFiniteDouble# :: Double# -> Bool
isNonFiniteDouble# d# =
  -- IEEE-754 binary64 layout: [sign:1 | biasedExp:11 (bits 62..52) | frac:52 (bits 51..0)].
  -- Both NaN and +/-Infinity have all 11 exponent bits set to 1 (0x7FF << 52 = 0x7FF0000000000000).
  let !bits = castDoubleToWord64# d#
      !(W64# expMask#) = 0x7FF0000000000000
  in isTrue# (eqWord64# (and64# bits expMask#) expMask#)

-- | Format a 'Double' using pure-Haskell Ryu (@d2s@) via 'finiteDoubleRyuPrim'
-- for finite values and caller-supplied 'BSB.Builder's for @NaN@,
-- @+Infinity@, and @-Infinity@.
--
-- For example:
--
-- * JSON (RFC 8259): @encodeDoubleBuilderWith nullB nullB nullB@
-- * CSV \/ IEEE: @encodeDoubleBuilder@ (emits @"NaN"@, @"Infinity"@, @"-Infinity"@)
--
-- >>> let nullB = encodeStaticAddr# "null"# 4#
-- >>> BSB.toLazyByteString (encodeDoubleBuilderWith nullB nullB nullB (0.0 / 0.0))
-- "null"
-- >>> BSB.toLazyByteString (encodeDoubleBuilderWith nullB nullB nullB 5.5)
-- "5.5"
{-# INLINE encodeDoubleBuilderWith #-}
encodeDoubleBuilderWith
  :: BSB.Builder -- ^ Builder for @NaN@
  -> BSB.Builder -- ^ Builder for @+Infinity@
  -> BSB.Builder -- ^ Builder for @-Infinity@
  -> Double
  -> BSB.Builder
encodeDoubleBuilderWith nanB posInfB negInfB d@(D# d#)
  | isNonFiniteDouble# d# =
      if isNaN d
        then nanB
        else if d > 0 then posInfB else negInfB
  | otherwise = BP.primBounded finiteDoubleRyuPrim d

-- | Fast zero-allocation 'BSB.Builder' for IEEE-754 'Double' using pure-Haskell
-- Ryu (@d2s@), emitting @"NaN"@, @"Infinity"@, and @"-Infinity"@ for
-- non-finite values.
--
-- >>> BSB.toLazyByteString (encodeDoubleBuilder 253.0)
-- "253.0"
-- >>> BSB.toLazyByteString (encodeDoubleBuilder (-1.0 / 0.0))
-- "-Infinity"
{-# INLINE encodeDoubleBuilder #-}
encodeDoubleBuilder :: Double -> BSB.Builder
encodeDoubleBuilder =
  encodeDoubleBuilderWith
    (encodeStaticAddr# "NaN"# 3#)
    (encodeStaticAddr# "Infinity"# 8#)
    (encodeStaticAddr# "-Infinity"# 9#)

-- | Format a 'Float' with caller-supplied 'BSB.Builder's for @NaN@,
-- @+Infinity@, and @-Infinity@. Finite values delegate to 'BSB.floatDec'.
{-# INLINE encodeFloatBuilderWith #-}
encodeFloatBuilderWith
  :: BSB.Builder -- ^ Builder for @NaN@
  -> BSB.Builder -- ^ Builder for @+Infinity@
  -> BSB.Builder -- ^ Builder for @-Infinity@
  -> Float
  -> BSB.Builder
encodeFloatBuilderWith nanB posInfB negInfB f@(F# f#)
  | isNonFiniteDouble# (float2Double# f#) =
      if isNaN f
        then nanB
        else if f > 0 then posInfB else negInfB
  | otherwise = BSB.floatDec f

-- | 'BSB.Builder' for IEEE-754 'Float', delegating finite values to
-- 'BSB.floatDec' and emitting @"NaN"@, @"Infinity"@, and @"-Infinity"@ for
-- non-finite values.
{-# INLINE encodeFloatBuilder #-}
encodeFloatBuilder :: Float -> BSB.Builder
encodeFloatBuilder =
  encodeFloatBuilderWith
    (encodeStaticAddr# "NaN"# 3#)
    (encodeStaticAddr# "Infinity"# 8#)
    (encodeStaticAddr# "-Infinity"# 9#)
