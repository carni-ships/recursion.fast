/-
  Standalone Lean 4.36.0 specification for Project Hoist Track A1:
  Extending `BipartiteMerkle.mchgBitWidth` / `mchgDropBits` / `mchgBwOfDrop`
  from 5-bit drops (`z ∈ {0, 8, 9..31}`, kept `225..256` bits)
  to 6-bit drops (`z ∈ {0, 8, 9..63}`, kept `193..256` bits)
  using the disjoint `0x40..0x7F` (`q = 1`) hdr5 band unlocked by H2 v3.
-/
namespace CleanSheet.A1Mchg6Bit

abbrev Word := BitVec 64

/-- Encodes byte-width code `bw`:
    - `bw ∈ 23..32`: legacy byte-aligned `8 * bw` kept bits (`0..72` dropped).
    - `bw ∈ 0..22`:  legacy `225 + bw` kept bits (`z = 31 - bw ∈ 9..31` dropped).
    - `bw ∈ 33..64`: NEW 6-bit band `224 - (bw - 33)` kept bits (`z = bw - 1 ∈ 32..63` dropped). -/
def mchgBitWidth6 (bw : Nat) : Nat :=
  if bw < 23 then 225 + bw
  else if 33 ≤ bw ∧ bw ≤ 64 then 256 - (bw - 1)
  else 8 * bw

/-- Number of dropped low bits (`256 - mchgBitWidth6 bw`). -/
def mchgDropBits6 (bw : Nat) : Nat := 256 - mchgBitWidth6 bw

/-- Inverse of `mchgDropBits6` across `z ∈ {0, 8, 9..63}`. -/
def mchgBwOfDrop6 (z : Nat) : Nat :=
  if z = 0 then 32
  else if z = 8 then 31
  else if 9 ≤ z ∧ z ≤ 31 then 31 - z
  else if 32 ≤ z ∧ z ≤ 63 then z + 1
  else 32

/-- Disjoint H2 v3 `hdr5` mask function (`0x40..0x7F` -> `b % 64`). -/
def mchgMask64Byte (b : Nat) : Word :=
  if (b / 64) % 4 = 1 then (BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF) <<< (b % 64)
  else if (b / 64) % 4 = 2 then (BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF) <<< (b % 32)
  else if (b % 16) < 4 then (BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF) <<< (8 * (b % 16))
  else BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF

/-- Tag emitted for 6-bit drop count `z ∈ 32..63` inside the disjoint `0x40..0x7F` band. -/
def tag6Bit (z : Nat) : Nat := 64 + z

theorem drop_roundtrip_all :
    (List.range 64).all (fun z =>
      if z = 0 || z = 8 || (9 ≤ z && z ≤ 63) then
        mchgDropBits6 (mchgBwOfDrop6 z) == z
      else true) = true := by decide

theorem tag6Bit_decodes_exact :
    (List.range 32).all (fun i =>
      let z := 32 + i
      let b := tag6Bit z
      (b / 64) % 4 == 1 &&
      mchgMask64Byte b == (BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF) <<< z &&
      mchgBitWidth6 (mchgBwOfDrop6 z) == 256 - z) = true := by decide

theorem disjoint_from_q2_q3 :
    (List.range 32).all (fun i =>
      let b := tag6Bit (32 + i)
      !(128 ≤ b && b ≤ 191) && !(224 ≤ b && b ≤ 255)) = true := by decide

#print axioms drop_roundtrip_all
#print axioms tag6Bit_decodes_exact
#print axioms disjoint_from_q2_q3

end CleanSheet.A1Mchg6Bit

namespace CleanSheet.A1Mchg6Bit

/-- Extended single-byte projection for `z ∈ 9..63` (`bw < 23` legacy or `33 ≤ bw ≤ 64` 6-bit).
    For `z ∈ 32..63`, `24 + z/8 ∈ 28..31`, staying strictly inside word 3 (bytes 24..31). -/
def trimMchgByte6 (z : Nat) (b : UInt8) (i : Nat) : UInt8 :=
  if i < 24 then b
  else if i < 24 + z / 8 then 0
  else if i = 24 + z / 8 then ((b.toNat / 2 ^ (z % 8)) * 2 ^ (z % 8)).toUInt8
  else b

theorem trimMchgByte6_in_word3 (z : Nat) (hz1 : 32 ≤ z) (hz2 : z ≤ 63) :
    28 ≤ 24 + z / 8 ∧ 24 + z / 8 ≤ 31 := by omega

theorem trimMchgByte6_idem (z : Nat) (b : UInt8) (i : Nat) :
    trimMchgByte6 z (trimMchgByte6 z b i) i = trimMchgByte6 z b i := by
  unfold trimMchgByte6
  by_cases h1 : i < 24
  · simp [h1]
  · by_cases h2 : i < 24 + z / 8
    · simp [h1, h2]
    · by_cases h3 : i = 24 + z / 8
      · subst h3
        have hn : ¬ (24 + z / 8 < 24) := by omega
        have hn2 : ¬ (24 + z / 8 < 24 + z / 8) := by omega
        have hp : 0 < 2 ^ (z % 8) := Nat.pow_pos (by decide)
        have hb : (b.toNat / 2 ^ (z % 8)) * 2 ^ (z % 8) < 256 :=
          Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) b.toNat_lt
        simp only [hn, hn2, ↓reduceIte, Nat.toUInt8, UInt8.toNat_ofNat',
          Nat.mod_eq_of_lt hb, Nat.mul_div_cancel _ hp]
      · simp [h1, h2, h3]

#print axioms trimMchgByte6_in_word3
#print axioms trimMchgByte6_idem

end CleanSheet.A1Mchg6Bit
