/-!
# SHA-256

A short implementation of SHA-256 over the Lean core (`UInt32` only).
`sha256Hex` is the lowercase hex digest used for certificate and ontology hashes.
-/

namespace MetaOntology

def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

private def hexNib (n : Nat) : Char :=
  "0123456789abcdef".toList.getD n '0'

private def u32Hex (x : UInt32) : String := Id.run do
  let mut s := ""
  for i in [0:8] do
    let shift : UInt32 := (7 - i).toUInt32 * 4
    s := s.push (hexNib ((x >>> shift) &&& 0xF).toNat)
  return s

private def beU32 (data : ByteArray) (i : Nat) : UInt32 :=
  let b0 := data.get! i |>.toUInt32
  let b1 := data.get! (i + 1) |>.toUInt32
  let b2 := data.get! (i + 2) |>.toUInt32
  let b3 := data.get! (i + 3) |>.toUInt32
  (b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3

/-- One 64-byte block of `data` at `off` into the state `hs` (eight words).
`w` is the message schedule, reused from block to block. -/
@[inline] private def compressBlock (hs : Array UInt32) (w : Array UInt32) (data : ByteArray) (off : Nat) :
    Array UInt32 × Array UInt32 := Id.run do
  let mut w := w
  for i in [0:16] do
    w := w.set! i (beU32 data (off + i * 4))
  for i in [16:64] do
    let w15 := w[i - 15]!
    let w2 := w[i - 2]!
    let s0 := rotr32 w15 7 ^^^ rotr32 w15 18 ^^^ (w15 >>> 3)
    let s1 := rotr32 w2 17 ^^^ rotr32 w2 19 ^^^ (w2 >>> 10)
    w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
  let mut a := hs[0]!
  let mut b := hs[1]!
  let mut c := hs[2]!
  let mut d := hs[3]!
  let mut e := hs[4]!
  let mut f := hs[5]!
  let mut g := hs[6]!
  let mut h := hs[7]!
  for i in [0:64] do
    let S1 := rotr32 e 6 ^^^ rotr32 e 11 ^^^ rotr32 e 25
    let ch := (e &&& f) ^^^ ((~~~e) &&& g)
    let temp1 := h + S1 + ch + sha256K[i]! + w[i]!
    let S0 := rotr32 a 2 ^^^ rotr32 a 13 ^^^ rotr32 a 22
    let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let temp2 := S0 + maj
    h := g
    g := f
    f := e
    e := d + temp1
    d := c
    c := b
    b := a
    a := temp1 + temp2
  return (#[hs[0]! + a, hs[1]! + b, hs[2]! + c, hs[3]! + d, hs[4]! + e, hs[5]! + f, hs[6]! + g, hs[7]! + h], w)

/-- SHA-256 digest of `msg`, 32 bytes. The full blocks are read from `msg` in
place; only the last block or two, with the padding, are copied. -/
def sha256Bytes (msg : ByteArray) : ByteArray := Id.run do
  let bitLen : UInt64 := msg.size.toUInt64 * 8
  let full := msg.size / 64
  let mut tail := msg.extract (full * 64) msg.size
  tail := tail.push 0x80
  while tail.size % 64 != 56 do
    tail := tail.push 0
  for i in [0:8] do
    let shift : UInt64 := (7 - i).toUInt64 * 8
    tail := tail.push ((bitLen >>> shift).toUInt8)
  let mut hs : Array UInt32 :=
    #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
  let mut w : Array UInt32 := Array.replicate 64 0
  for bi in [0:full] do
    (hs, w) := compressBlock hs w msg (bi * 64)
  for bi in [0:tail.size / 64] do
    (hs, w) := compressBlock hs w tail (bi * 64)
  let mut out : ByteArray := ByteArray.empty
  for x in hs do
    out := out.push ((x >>> 24).toUInt8)
    out := out.push ((x >>> 16).toUInt8)
    out := out.push ((x >>> 8).toUInt8)
    out := out.push (x.toUInt8)
  return out

/-- The lowercase hex digest of raw bytes: the fingerprint of a file as read. -/
def sha256HexOfBytes (msg : ByteArray) : String :=
  let dig := sha256Bytes msg
  Id.run do
    let mut out := ""
    for i in [0:dig.size] do
      let b := dig.get! i |>.toNat
      out := out.push (hexNib (b / 16))
      out := out.push (hexNib (b % 16))
    return out

/-- Lowercase hex SHA-256 of a UTF-8 string. -/
def sha256Hex (s : String) : String :=
  sha256HexOfBytes s.toUTF8

end MetaOntology
