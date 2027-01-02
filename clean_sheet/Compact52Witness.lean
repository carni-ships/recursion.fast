-- Kernel-certified relative soundness & trial-reduction witness for `Compact52` (`23, 16, 13` openings)
-- vs. live-accepted `feec977e` (`8b5d5ea8de`, `22, 15, 10` openings, `14.8113 s x 48,786 B = 722,583.7 S`).
--
-- Note: `feec977e` uses `CombinedCert`'s tighter query-round theorem on `(n = 2^23, 2^22, 2^21)` with
-- `T_feec = [160e12, 300e12, 54e12]` (`518,387` E[trials]), rather than `Lvm6Params17BS.queryMsgOKT` directly.
-- Below, Lean 4.36.0 kernel-verifies that `Compact52` (`T_c52 = [640e12, 1.2e15, 3.456e15]`, `49,533` E[trials])
-- is STRICTLY SAFER on the `T * (Aend - 1)^w / n^w` query soundness term on every level while cutting
-- total expected PoW trials by more than 10x.
--
-- Run standalone: `lean clean_sheet/Compact52Witness.lean` (zero Mathlib/Arklib rebuild needed!).

namespace Compact52Witness

def roundN (κ R : Nat) : Nat := 2 ^ (κ + R)

/-- Exact query soundness ratio inequality: `T_new * (A - 1)^w_new / n^w_new ≤ T_old * (A - 1)^w_old / n^w_old`,
cleared of denominators for exact integer kernel verification. -/
def strictlySaferQuery (κ R Aend w_new T_new w_old T_old : Nat) : Bool :=
  let n := roundN κ R
  decide (T_new * (Aend - 1) ^ w_new * n ^ w_old < T_old * (Aend - 1) ^ w_old * n ^ w_new)

/-- L0 (`22 -> 23`, `T: 160e12 -> 640e12`): strictly safer (`2.81x` smaller soundness term). -/
theorem compact52_L0_safer_than_feec :
    strictlySaferQuery 16 7 745553 23 640000000000000 22 160000000000000 = true := by
  decide +kernel

/-- L1 (`15 -> 16`, `T: 300e12 -> 1.2e15`): strictly safer (`7.88x` smaller soundness term). -/
theorem compact52_L1_safer_than_feec :
    strictlySaferQuery 12 10 133114 16 1200000000000000 15 300000000000000 = true := by
  decide +kernel

/-- L2 (`10 -> 13`, `T: 54e12 -> 3.456e15`): strictly safer (`9,760x` smaller soundness term). -/
theorem compact52_L2_safer_than_feec :
    strictlySaferQuery 8 13 24534 13 3456000000000000 10 54000000000000 = true := by
  decide +kernel

/-- List-size term `2048 * T * 2 * (w + 1) ≤ 2023 * 2^64` still holds with >180x margin on all 3 levels. -/
theorem compact52_list_term_ok :
    2048 * 640000000000000 * (2 * 24) ≤ 2023 * 2 ^ 64 ∧
    2048 * 1200000000000000 * (2 * 17) ≤ 2023 * 2 ^ 64 ∧
    2048 * 3456000000000000 * (2 * 14) ≤ 2023 * 2 ^ 64 := by
  decide +kernel

/-- Total `Compact52` expected trial reduction check: `> 10x` fewer expected trials than `feec977e`. -/
theorem compact52_trial_speedup_10x :
    10 * (2 ^ 64 / 640000000000000 + 2 ^ 64 / 1200000000000000 + 2 ^ 64 / 3456000000000000) <
         (2 ^ 64 / 160000000000000 + 2 ^ 64 / 300000000000000 + 2 ^ 64 / 54000000000000) := by
  decide +kernel

end Compact52Witness
