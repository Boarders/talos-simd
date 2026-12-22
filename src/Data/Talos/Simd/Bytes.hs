{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE UnboxedTuples #-}

-- | Low-level, zero-allocation 'ByteArray#' slice comparison and copying
-- helpers for decoders and encoders.
--
-- Slice functions in this module take @(off#, len#)@ pairs (byte offset and
-- byte length), whereas "Data.Talos.Simd.Buffer" and "Data.Talos.Simd.Utf8"
-- instead use half-open @[start, end)@ bounds.
--
-- === Inputs we use throughout the docstring examples:
--
-- >>> let lemma = fromByteString "Yoneda: Nat(Hom(A,-), F) ~= F(A)"
-- >>> let functor = fromByteString "endofunctor"
module Data.Talos.Simd.Bytes
  ( eqRawSliceAddr#
  , eqRawSliceByteArray#
  , hasPrefixSliceByteArray#
  , copySliceToByteString#
  , copyByteArrayBuilder#
  , encodeStaticAddr#
  ) where

import qualified Data.ByteString as BS
import qualified Data.ByteString.Builder as BSB
import Data.ByteString.Builder.Internal
  ( BufferRange(..), BuildStep, bufferFull, builder )
import qualified Data.ByteString.Internal as BSI
import Foreign.Ptr (minusPtr, plusPtr)
import GHC.Exts
import GHC.IO (IO(..), unsafeDupablePerformIO)

-- $setup
-- >>> :set -XMagicHash -XOverloadedStrings
-- >>> import qualified Data.ByteString.Builder as BSB
-- >>> import Data.Talos.Simd.Buffer (PaddedBuffer(..), fromByteString)
-- >>> import Data.Talos.Simd.Bytes

-- | Compare a slice \([\mathrm{off}, \mathrm{off} + \mathrm{len})\) of @ba@
-- against a static 'Addr#' literal of length @expLen@ with zero heap allocation.
--
-- __Preconditions:__
--
-- * \(0 \le \mathrm{off}\)
-- * \(0 \le \mathrm{len}\)
-- * \(\mathrm{off} + \mathrm{len} \le \mathrm{sizeofByteArray\#}\;\mathrm{ba}\)
-- * \(0 \le \mathrm{expLen}\), with at least \(\mathrm{expLen}\) readable bytes at @lit@
--
-- >>> eqRawSliceAddr# (pbBytes lemma) 0# 6# "Yoneda"# 6#
-- True
-- >>> eqRawSliceAddr# (pbBytes lemma) 0# 6# "Kan"# 3#
-- False
{-# INLINE eqRawSliceAddr# #-}
eqRawSliceAddr#
  :: ByteArray# -- ^ @ba@ — source byte array
  -> Int#       -- ^ @off@ — slice start byte offset
  -> Int#       -- ^ @len@ — slice length in bytes
  -> Addr#      -- ^ @lit@ — pointer to static literal bytes
  -> Int#       -- ^ @expLen@ — expected literal length in bytes
  -> Bool
eqRawSliceAddr# ba off len lit expLen
  | isTrue# (len <# 0#)      = False
  | isTrue# (len /=# expLen) = False
  | isTrue# (len ==# 0#)     = True
  | otherwise = go 0#
  where
    go i
      | isTrue# (i >=# len) = True
      | otherwise =
          let !a = indexWord8Array# ba (off +# i)
              !b = indexWord8OffAddr# lit i
          in if isTrue# (eqWord8# a b)
               then go (i +# 1#)
               else False

-- | Compare a slice \([\mathrm{off}, \mathrm{off} + \mathrm{len})\) of @ba@
-- against \([0, \mathrm{expLen})\) of @expBa@ with zero heap allocation.
--
-- __Preconditions:__
--
-- * \(0 \le \mathrm{off}\)
-- * \(0 \le \mathrm{len}\)
-- * \(\mathrm{off} + \mathrm{len} \le \mathrm{sizeofByteArray\#}\;\mathrm{ba}\)
-- * \(0 \le \mathrm{expLen} \le \mathrm{sizeofByteArray\#}\;\mathrm{expBa}\)
--
-- >>> let nat = fromByteString "Nat"
-- >>> eqRawSliceByteArray# (pbBytes lemma) 8# 3# (pbBytes nat) 3#
-- True
{-# INLINE eqRawSliceByteArray# #-}
eqRawSliceByteArray#
  :: ByteArray# -- ^ @ba@ — source byte array
  -> Int#       -- ^ @off@ — slice start byte offset
  -> Int#       -- ^ @len@ — slice length in bytes
  -> ByteArray# -- ^ @expBa@ — expected byte array (compared from offset 0)
  -> Int#       -- ^ @expLen@ — expected length in bytes
  -> Bool
eqRawSliceByteArray# ba off len expBa expLen
  | isTrue# (len <# 0#)      = False
  | isTrue# (len /=# expLen) = False
  | isTrue# (len ==# 0#)     = True
  | otherwise                = isTrue# (compareByteArrays# ba off expBa 0# len ==# 0#)

-- | Test whether \([\mathrm{off}, \mathrm{off} + \mathrm{len})\) of @ba@ starts
-- with \([0, \mathrm{prefLen})\) of @prefBa@ with zero heap allocation.
--
-- __Preconditions:__
--
-- * \(0 \le \mathrm{off}\)
-- * \(0 \le \mathrm{len}\)
-- * \(\mathrm{off} + \mathrm{len} \le \mathrm{sizeofByteArray\#}\;\mathrm{ba}\)
-- * \(0 \le \mathrm{prefLen} \le \mathrm{sizeofByteArray\#}\;\mathrm{prefBa}\)
--
-- >>> let endo = fromByteString "endo"
-- >>> hasPrefixSliceByteArray# (pbBytes functor) 0# 11# (pbBytes endo) 4#
-- True
{-# INLINE hasPrefixSliceByteArray# #-}
hasPrefixSliceByteArray#
  :: ByteArray# -- ^ @ba@ — source byte array
  -> Int#       -- ^ @off@ — slice start byte offset
  -> Int#       -- ^ @len@ — slice length in bytes
  -> ByteArray# -- ^ @prefBa@ — prefix byte array (compared from offset 0)
  -> Int#       -- ^ @prefLen@ — prefix length in bytes
  -> Bool
hasPrefixSliceByteArray# ba off len prefBa prefLen
  | isTrue# (len <# 0#)      = False
  | isTrue# (prefLen <# 0#)  = False
  | isTrue# (len <# prefLen) = False
  | isTrue# (prefLen ==# 0#) = True
  | otherwise                = isTrue# (compareByteArrays# ba off prefBa 0# prefLen ==# 0#)

-- | Copy \([\mathrm{off}, \mathrm{off} + \mathrm{len})\) from a 'ByteArray#'
-- into a fresh strict 'BS.ByteString'. Returns 'BS.empty' when \(\mathrm{len} \le 0\).
--
-- __Preconditions__ (when \(0 < \mathrm{len}\)):
--
-- * \(0 \le \mathrm{off}\)
-- * \(\mathrm{off} + \mathrm{len} \le \mathrm{sizeofByteArray\#}\;\mathrm{ba}\)
--
-- >>> copySliceToByteString# (pbBytes lemma) 8# 12#
-- "Nat(Hom(A,-)"
{-# INLINE copySliceToByteString# #-}
copySliceToByteString#
  :: ByteArray# -- ^ @ba@ — source byte array
  -> Int#       -- ^ @off@ — slice start byte offset
  -> Int#       -- ^ @len@ — slice length in bytes
  -> BS.ByteString
copySliceToByteString# ba off len
  | isTrue# (len <=# 0#) = BS.empty
  | otherwise = unsafeDupablePerformIO $
      BSI.create (I# len) $ \dstPtr -> IO $ \s0 ->
        let !(Ptr addr#) = dstPtr
            !s1 = copyByteArrayToAddr# ba off addr# len s0
        in (# s1, () #)

-- | Stream \([\mathrm{off}, \mathrm{off} + \mathrm{len})\) of a 'ByteArray#'
-- directly into a 'BSB.Builder' with chunked 'copyByteArrayToAddr#' bulk copies.
--
-- __Preconditions__ (when \(0 < \mathrm{len}\)):
--
-- * \(0 \le \mathrm{off}\)
-- * \(\mathrm{off} + \mathrm{len} \le \mathrm{sizeofByteArray\#}\;\mathrm{ba}\)
--
-- >>> BSB.toLazyByteString (copyByteArrayBuilder# (pbBytes functor) 4# 7#)
-- "functor"
{-# INLINE copyByteArrayBuilder# #-}
copyByteArrayBuilder#
  :: ByteArray# -- ^ @ba@ — source byte array
  -> Int#       -- ^ @off@ — slice start byte offset
  -> Int#       -- ^ @len@ — slice length in bytes
  -> BSB.Builder
copyByteArrayBuilder# ba# off# len#
  | isTrue# (len# <=# 0#) = mempty
  | otherwise = builder $ \k -> go off# len# k
  where
    go srcOff remLen k (BufferRange op@(Ptr op#) ope) =
      let !(I# avail#) = ope `minusPtr` op
      in if isTrue# (avail# <=# 0#)
           then pure $ bufferFull 1 op (go srcOff remLen k)
           else if isTrue# (remLen <=# avail#)
             then do
               IO $ \s -> (# copyByteArrayToAddr# ba# srcOff op# remLen s, () #)
               k (BufferRange (op `plusPtr` I# remLen) ope)
             else do
               IO $ \s -> (# copyByteArrayToAddr# ba# srcOff op# avail# s, () #)
               go (srcOff +# avail#) (remLen -# avail#) k (BufferRange (op `plusPtr` I# avail#) ope)

-- | Copy a compile-time static 'Addr#' literal of known length directly into
-- the 'BSB.Builder' buffer.
--
-- __Preconditions__ (when \(0 < \mathrm{len}\)):
--
-- * At least \(\mathrm{len}\) readable bytes are available at @src#@.
--
-- >>> BSB.toLazyByteString (encodeStaticAddr# "adjunction"# 10#)
-- "adjunction"
{-# INLINE encodeStaticAddr# #-}
encodeStaticAddr#
  :: Addr# -- ^ @src#@ — pointer to static bytes
  -> Int#  -- ^ @len@ — number of bytes to copy
  -> BSB.Builder
encodeStaticAddr# src# len#
  | isTrue# (len# <=# 0#) = mempty
  | otherwise = builder $ \k -> go k
  where
    go :: BuildStep a -> BuildStep a
    go k (BufferRange op@(Ptr op#) ope)
      | ope `minusPtr` op < I# len# =
          pure $ bufferFull (I# len#) op (go k)
      | otherwise = do
          IO $ \s -> (# copyAddrToAddr# src# op# len# s, () #)
          k (BufferRange (op `plusPtr` I# len#) ope)
