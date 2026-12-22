# Changelog

## 0.1.0.0

* Initial release of `talos-simd`.
* `Data.Talos.Simd.Buffer`: 64-byte-aligned, ASCII-space-padded `PaddedBuffer`
  with `Eq`, `Show`, `NFData`, UTF-8 `IsString`, `stripBomBS`,
  `fromByteString`, `fromByteStringStripBom`, `fromByteStringIO`,
  `fromByteStringPair`, `fromByteStringPairIO`, `readPaddedFile`,
  `toByteString`, and `sliceToByteString`.
* `Data.Talos.Simd.Vec16` & `Data.Talos.Simd.Swar`: 128-bit `Word8X16#` SIMD
  primitives (GHC >= 10.0, with a `-f-simd` stub for GHCi/HLS) and 64-bit
  borrow-free SWAR primitives for byte matching, movemask reduction, ASCII
  fast-path checks, and first-match lane indexing.
* `Data.Talos.Simd.BitLogic`: 64-bit block bitmask helpers (`w64#`,
  `validBlockMask#`, `prefixXor#`, `escapeStep#`, `fastPopCnt64#`,
  `writeBitIndexes#`).
* `Data.Talos.Simd.Utf8`: RFC 3629 UTF-8 state-machine validators
  (`Utf8Accept#`, `Utf8Reject#`, `stepUtf8#`, `validateUtf8Block#`,
  `validateUtf8Block64#`, `validateUtf8Range#`, `validateUtf8BS`) and
  codepoint encoder (`writeUtf8#`).
* `Data.Talos.Simd.Bytes`: unboxed `ByteArray#` / `Addr#` slice comparison,
  copying, and `Builder` helpers (`eqRawSliceAddr#`, `eqRawSliceByteArray#`,
  `hasPrefixSliceByteArray#`, `copySliceToByteString#`,
  `copyByteArrayBuilder#`, `encodeStaticAddr#`).
* `Data.Talos.Simd.Number.*`: Eisel-Lemire decimal-to-`Double` parsing
  (`EiselLemire`), Ryu `d2s` shortest-representation `Double` formatting
  (`Ryu`), and 2-digits-at-a-time decimal integer / `BoundedPrim` / `Builder`
  encoders (`Decimal`).
