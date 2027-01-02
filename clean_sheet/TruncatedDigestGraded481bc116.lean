namespace Multiproof.TruncatedMerkle.Graded

set_option exponentiation.threshold 2048

def wordLabelK (k : Nat) (w : BitVec 64) : BitVec 64 := (w >>> k) <<< k
def trailingBitsK (k : Nat) (w : BitVec 64) : Nat := w.toNat % 2 ^ k

theorem wordLabelK_four_eq (w : BitVec 64) :
    (wordLabelK 4 w).toNat = w.toNat / 2 ^ 4 * 2 ^ 4 := by
  simp only [wordLabelK, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  apply Nat.mod_eq_of_lt
  calc w.toNat / 2 ^ 4 * 2 ^ 4 ≤ w.toNat := Nat.div_mul_le_self _ _
    _ < 2 ^ 64 := w.isLt

theorem wordLabelK_idempotent (k : Nat) (w : BitVec 64) :
    wordLabelK k (wordLabelK k w) = wordLabelK k w := by
  apply BitVec.eq_of_toNat_eq
  simp only [wordLabelK, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have hlt : w.toNat / 2 ^ k * 2 ^ k < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) w.isLt
  rw [Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel _ (Nat.two_pow_pos k), Nat.mod_eq_of_lt hlt]

theorem restore_wordLabelK_inj {k : Nat} {a b : BitVec 64}
    (h1 : wordLabelK k a = wordLabelK k b)
    (h2 : trailingBitsK k a = trailingBitsK k b) : a = b := by
  apply BitVec.eq_of_toNat_eq
  have hto : ∀ w : BitVec 64, (wordLabelK k w).toNat = w.toNat / 2 ^ k * 2 ^ k := by
    intro w
    simp only [wordLabelK, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    apply Nat.mod_eq_of_lt
    calc w.toNat / 2 ^ k * 2 ^ k ≤ w.toNat := Nat.div_mul_le_self _ _
      _ < 2 ^ 64 := w.isLt
  have hdiv : a.toNat / 2 ^ k = b.toNat / 2 ^ k := by
    have heq := congrArg BitVec.toNat h1
    rw [hto a, hto b] at heq
    exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos k) heq
  calc a.toNat = 2 ^ k * (a.toNat / 2 ^ k) + a.toNat % 2 ^ k := (Nat.div_add_mod _ _).symm
    _ = 2 ^ k * (b.toNat / 2 ^ k) + b.toNat % 2 ^ k := by dsimp [trailingBitsK] at h2; rw [hdiv, h2]
    _ = b.toNat := Nat.div_add_mod _ _

def kOfDepth22 (d : Nat) : Nat :=
  if d = 1 then 8
  else if d ≤ 14 then 10
  else if d ≤ 20 then 12
  else 16

def cOfDepth22 (d : Nat) : Nat :=
  if d = 1 then 1
  else if d ≤ 14 then 4
  else if d ≤ 20 then 5
  else 10

def leafTagK (k : Nat) : UInt8 := UInt8.ofNat (0xC0 + (k % 32))
def innerTagK (k : Nat) : UInt8 := UInt8.ofNat (0xE0 + (k % 32))

theorem graded_schedule_ok :
    (List.range 22).all (fun i =>
      let d := i + 1
      let k := kOfDepth22 d
      decide (8 ≤ k ∧ k ≤ 16 ∧ (leafTagK k).toNat < (innerTagK k).toNat)) = true := by
  decide +kernel

def factNat : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

def bandOK (k C : Nat) : Bool :=
  decide (2 ^ (240 * C + 30) ≤ factNat C * 2 ^ (C * (256 - k + 1)))

theorem all_bands_pass_g0 :
    bandOK 10 4 = true ∧ bandOK 12 5 = true ∧ bandOK 16 10 = true ∧
    bandOK 11 4 = false ∧ bandOK 13 5 = false ∧ bandOK 17 10 = false := by
  decide +kernel

def deltaA (H : Nat) (c : Nat → Nat) : Nat :=
  (List.range H).foldl (fun acc i => acc + (c (i + 1) - 1) * 2 ^ (H - (i + 1))) 0

theorem deltaA_481bc116_ok :
    deltaA 22 cOfDepth22 < 2 ^ 22 * 4 := by
  decide +kernel

end Multiproof.TruncatedMerkle.Graded
