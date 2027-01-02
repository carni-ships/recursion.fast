-- Kernel-certified Level-0 witness for `rate0 = 1` (2x blowup, n = 2^19 = 524,288 leaves — HALVED vs. fc9ea782's 2^20!)
-- Reuses exact `fc9ea782` (`Lvm6Params17.lean`) definitions of `jl`, `bigM`, `sixSum`, `admissibleFast`, `foldRoundOK`, `queryMsgOK`.

namespace Rate0OneWitness

def jl (n a r : Nat) : Nat := n * (a - r) / (a * a - n * r)
def bigM (d A m D : Nat) : Nat := min D ((m * A - D - 1) / d)
abbrev qE : Nat := 2 ^ 128
def roundN (κ R : Nat) : Nat := 2 ^ (κ + R)
def roundD (κ k : Nat) : Nat := 2 ^ κ - 1 + k
def roundA (k Aend j : Nat) : Nat := Aend - (k - j)

def sixSum (c d e N : Nat) : Int :=
  6 * c * e * (N + 1) + d * N * (N + 1) * (2 * N + 1) - 3 * (c + d * e) * N * (N + 1)

def admissibleFast (n d A m D B : Nat) : Bool :=
  let M := bigM d A m D
  decide (1 ≤ d) && decide (A ≤ n) && decide (1 ≤ m) && decide (1 ≤ M) &&
    decide ((n : Int) * sixSum m 1 (D + 1) (min (m - 1) M) < sixSum (m * A - D) d (D + 1) M) &&
    decide (d + 1 < B) && decide (B < A) && decide (n * (d + 1) < B * B)

def foldRoundOK (κ R k Aend j m D B budget : Nat) : Bool :=
  let n := roundN κ R
  let d := roundD κ k
  let A := roundA k Aend j
  admissibleFast n d A m D B && decide (n * d < (A - 1) * (A - 1)) &&
    decide (n * (n - 1) / 2 ≤ qE) &&
    decide (jl n B (d + 1) + 2 * jl n (A - 1) d ≤ budget) &&
    decide (D ^ 2 * (A - B) ^ 2 + 4 * d ^ 2 * bigM d A m D ^ 2 * D ^ 3 * n ^ 2 ≤
      (budget - jl n B (d + 1) - 2 * jl n (A - 1) d) * qE * (A - B) ^ 2)

def foldBudget (g : Nat) : Nat := 7 * 2 ^ (g - 3)

def queryMsgOK (κ R Aend w ℓ' g : Nat) : Bool :=
  let n := roundN κ R
  decide (8 * (Aend - 1) ^ w * qE + 8 * (w + 1) * ℓ' * n ^ w ≤ 7 * 2 ^ g * n ^ w)

/-- Baseline fc9ea782 (`R = 2`, `n = 2^20`, `w = 114`, `foldGrind = 10`, `queryGrind = 16`). -/
theorem baseline_R2_ok :
    (List.range 6).all (fun i => foldRoundOK 18 2 6 529622 (i + 1) 28 4631 529616 (foldBudget 10)) = true ∧
    queryMsgOK 18 2 529622 114 1 16 = true := by
  decide +kernel

/-- NEW: Certified `rate0 = 1` (`R = 1`, `n = 2^19 = 524,288` leaves — HALF of `fc9ea782`!), `ell' = 19`, `q = 232`. -/
theorem rate0_one_R1_ok :
    (List.range 6).all (fun i => foldRoundOK 18 1 6 374739 (i + 1) 26 43570 374733 (foldBudget 10)) = true ∧
    jl (roundN 18 1) (374739 - 6) (roundD 18 6) = 19 ∧
    queryMsgOK 18 1 374739 232 19 16 = true ∧
    queryMsgOK 18 1 374739 231 19 16 = false := by
  decide +kernel

/-- Tighter list-size alternative (`ell' = 10`, `q = 240`, `m = 16`). -/
theorem rate0_one_R1_ell10_ok :
    (List.range 6).all (fun i => foldRoundOK 18 1 6 378739 (i + 1) 16 30316 378733 (foldBudget 10)) = true ∧
    jl (roundN 18 1) (378739 - 6) (roundD 18 6) = 10 ∧
    queryMsgOK 18 1 378739 240 10 16 = true := by
  decide +kernel

/-- Even tighter list-size alternative (`ell' = 6`, `q = 248`, `m = 16`). -/
theorem rate0_one_R1_ell6_ok :
    (List.range 6).all (fun i => foldRoundOK 18 1 6 382739 (i + 1) 16 94316 382733 (foldBudget 10)) = true ∧
    jl (roundN 18 1) (382739 - 6) (roundD 18 6) = 6 ∧
    queryMsgOK 18 1 382739 248 6 16 = true := by
  decide +kernel

end Rate0OneWitness
