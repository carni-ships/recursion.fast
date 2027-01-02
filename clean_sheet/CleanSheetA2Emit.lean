import CleanSheetCore
import CleanSheetCodec

namespace CleanSheetA2Emit

open CleanSheetCore CleanSheetCodec

def wr902eBytes : Nat := 95601

def packedDigestBytes (drop_z : Nat) : Nat :=
  24 + (8 - drop_z / 8)

def omittedBytes (drop_z : Nat) : Nat :=
  drop_z / 8

theorem packed_plus_omitted_eq_32 (drop_z : Nat) (hz : drop_z ≤ 63) :
    packedDigestBytes drop_z + omittedBytes drop_z = 32 := by
  unfold packedDigestBytes omittedBytes
  omega

theorem savings_6bit_bounds (drop_z : Nat) (hz1 : 32 ≤ drop_z) (hz2 : drop_z ≤ 63) :
    4 ≤ omittedBytes drop_z ∧ omittedBytes drop_z ≤ 7 ∧
    25 ≤ packedDigestBytes drop_z ∧ packedDigestBytes drop_z ≤ 28 := by
  unfold omittedBytes packedDigestBytes
  omega

theorem max_wr_target_gap :
    wr902eBytes - 131 * omittedBytes 32 = combinedMaxTarget ∧
    combinedMaxTarget = 95077 := by decide

theorem max_wr_drop48_target :
    wr902eBytes - 131 * omittedBytes 48 = 94815 ∧ 94815 < combinedMaxTarget := by decide

#print axioms packed_plus_omitted_eq_32
#print axioms savings_6bit_bounds
#print axioms max_wr_target_gap
#print axioms max_wr_drop48_target

end CleanSheetA2Emit
