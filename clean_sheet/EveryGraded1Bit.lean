namespace EveryGraded1Bit

def trimWord (k : Nat) (w : BitVec 64) : BitVec 64 :=
  (w >>> k) <<< k

def lowBits (k : Nat) (w : BitVec 64) : Nat :=
  w.toNat % (2 ^ k)

def leafTag (k : Nat) : UInt8 :=
  UInt8.ofNat (0xC0 + (k % 32))

def innerTag (k : Nat) : UInt8 :=
  UInt8.ofNat (0xE0 + (k % 32))

theorem trimWord_idempotent (k : Nat) (w : BitVec 64) :
    trimWord k (trimWord k w) = trimWord k w := by
  apply BitVec.eq_of_toNat_eq
  simp only [trimWord, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have hlt : w.toNat / 2 ^ k * 2 ^ k < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) w.isLt
  rw [Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel _ (Nat.two_pow_pos k), Nat.mod_eq_of_lt hlt]

theorem restoreWord_injective {k : Nat} {a b : BitVec 64}
    (hf : trimWord k a = trimWord k b) (hb : lowBits k a = lowBits k b) : a = b := by
  apply BitVec.eq_of_toNat_eq
  have hfa : (trimWord k a).toNat = (a.toNat / 2 ^ k) * 2 ^ k := by
    simp only [trimWord, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow]
    apply Nat.mod_eq_of_lt
    have ha : a.toNat < 2 ^ 64 := a.isLt
    calc a.toNat / 2 ^ k * 2 ^ k ≤ a.toNat := Nat.div_mul_le_self _ _
      _ < 2 ^ 64 := ha
  have hfb : (trimWord k b).toNat = (b.toNat / 2 ^ k) * 2 ^ k := by
    simp only [trimWord, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow]
    apply Nat.mod_eq_of_lt
    have hb' : b.toNat < 2 ^ 64 := b.isLt
    calc b.toNat / 2 ^ k * 2 ^ k ≤ b.toNat := Nat.div_mul_le_self _ _
      _ < 2 ^ 64 := hb'
  have hdiv : a.toNat / 2 ^ k = b.toNat / 2 ^ k := by
    have heq := congrArg BitVec.toNat hf
    rw [hfa, hfb] at heq
    exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos k) heq
  have hmod : a.toNat % 2 ^ k = b.toNat % 2 ^ k := hb
  calc a.toNat = 2 ^ k * (a.toNat / 2 ^ k) + a.toNat % 2 ^ k := (Nat.div_add_mod _ _).symm
    _ = 2 ^ k * (b.toNat / 2 ^ k) + b.toNat % 2 ^ k := by rw [hdiv, hmod]
    _ = b.toNat := Nat.div_add_mod _ _

theorem tags_disjoint_and_injective :
    (List.range 32).all (fun k =>
      decide ((leafTag k).toNat ≥ 0xC0 ∧ (leafTag k).toNat ≤ 0xDF ∧
              (innerTag k).toNat ≥ 0xE0 ∧ (innerTag k).toNat ≤ 0xFF ∧
              (leafTag k).toNat ≠ (innerTag k).toNat)) = true ∧
    (List.range 32).all (fun i =>
      (List.range 32).all (fun j =>
        decide (leafTag i = leafTag j → i = j) &&
        decide (innerTag i = innerTag j → i = j))) = true := by
  decide +kernel

theorem savings_dominate_fixed_252 :
    (8 + 16 + 24 + 31) > 4 * (4 * 4) := by
  decide +kernel

theorem fixed_252_is_k4 (w : BitVec 64) :
    (trimWord 4 w).toNat = (w.toNat / 16) * 16 := by
  simp only [trimWord, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  apply Nat.mod_eq_of_lt
  calc w.toNat / 16 * 16 ≤ w.toNat := Nat.div_mul_le_self _ _
    _ < 2 ^ 64 := w.isLt

end EveryGraded1Bit
