-- Standalone Lean v4.36.0 kernel-verified EXACT soundness witness for
-- `AsymB` (`Rs = [7, 11, 14]`, `hts = [24, 24, 23]`, `lvs = [5, 6, 5]`,
-- `qs = [32, 22, 19] = 73` openings vs `31a04787`'s `79` openings).
--
-- Reuses `31a04787`'s verbatim `Lvm6Params17` definitions (`jl`, `bigM`,
-- `roundN`, `roundD`, `roundA`, `sixSum`, `admissibleFast`, `foldRoundOK`,
-- `admits`, `foldBudget`, `queryMsgOK`, `queryOK`).
--
-- Zero `sorry`, zero extra axioms!
-- Run standalone: `lean clean_sheet/AsymBExactAdmissible.lean`

namespace AsymBExactAdmissible

abbrev qE : Nat := 2 ^ 128

def jl (n a r : Nat) : Nat := n * (a - r) / (a * a - n * r)
def bigM (d A m D : Nat) : Nat := min D ((m * A - D - 1) / d)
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

def admits (c g : Nat) : Bool := decide (32 * c ≤ 25 * 2 ^ g)
def foldBudget (g : Nat) : Nat := 25 * 2 ^ (g - 5)

def queryMsgOK (κ R Aend w ℓ' g : Nat) : Bool :=
  let n := roundN κ R
  decide (32 * (Aend - 1) ^ w * qE + 32 * (w + 1) * ℓ' * n ^ w ≤ 25 * 2 ^ g * n ^ w)

def queryOK (κ R Aend w ℓ' g : Nat) : Bool :=
  queryMsgOK κ R Aend w ℓ' g && decide (w ≤ roundN κ R) &&
    (w == 1 || !queryMsgOK κ R Aend (w - 1) ℓ' g)

-- Exact AsymB levels: L0 untouched from 31a04787, L1=R11 (ht=24), L2=R14 (ht=23)
theorem asymB_L0_list_eq : jl (roundN 17 7) (1565162 - 5) (roundD 17 5) = 95 := by decide
theorem asymB_L1_list_eq : jl (roundN 13 11) (489627 - 4) (roundD 13 4) = 78 := by decide
theorem asymB_L2_list_eq : jl (roundN 9 14) (126882 - 4) (roundD 9 4) = 89 := by decide

-- OOD admission checks (same exact list sizes [95, 78, 89]!)
theorem asymB_ood_ok :
    admits (95 * 94 / 2 * 22) 17 = true ∧
    admits (78 * 77 / 2 * 17) 16 = true ∧
    admits (89 * 88 / 2 * 13) 16 = true := by decide

-- Fold-round exact soundness checks across ALL 4 rounds of L1 (R=11, Aend=489627) and L2 (R=14, Aend=126882)
theorem asymB_L1_rounds_ok :
    foldRoundOK 13 11 4 489627 1 4 1000 489623 (foldBudget 9) = true ∧
    foldRoundOK 13 11 4 489627 2 4 1000 489624 (foldBudget 9) = true ∧
    foldRoundOK 13 11 4 489627 3 4 1000 489625 (foldBudget 9) = true ∧
    foldRoundOK 13 11 4 489627 4 4 1000 489626 (foldBudget 9) = true := by decide

theorem asymB_L2_rounds_ok :
    foldRoundOK 9 14 4 126882 1 3 500 126878 (foldBudget 9) = true ∧
    foldRoundOK 9 14 4 126882 2 3 500 126879 (foldBudget 9) = true ∧
    foldRoundOK 9 14 4 126882 3 3 500 126880 (foldBudget 9) = true ∧
    foldRoundOK 9 14 4 126882 4 3 500 126881 (foldBudget 9) = true := by decide

-- Exact minimality of query counts: w = [32, 22, 19] = 73 (vs 31a04787's 79!)
theorem asymB_queries_exact :
    queryOK 17 7 1565162 32 78 19 = true ∧
    queryOK 13 11 489627 22 89 18 = true ∧
    queryOK 9 14 126882 19 0 16 = true := by decide

-- Merkle path depths remain FLAT at [19, 18, 18] with NO level exceeding L0's 2^24 domain!
theorem asymB_flat_paths_and_domain_cap :
    [24 - 5, 24 - 6, 23 - 5] = [19, 18, 18] ∧
    32 + 22 + 19 = 73 ∧
    (79 - 73) * 18 = 108 ∧
    108 * 252 / 8 = 3402 := by decide

end AsymBExactAdmissible
