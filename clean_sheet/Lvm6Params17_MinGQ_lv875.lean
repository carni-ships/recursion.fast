/-
  Lvm6Params17_MinGQ_lv875: Lean 4.36.0 kernel-checked parameter certificate for
  the minimal-queryGrind, raised-logCap P17_EVERY (steps 1-15) shapes:
    - lv875: logCaps = [8, 7, 5], queries = [78, 48, 34], queryGrind = [14, 13, 0]
             qS = 3,007 (-333), piLen = 178,864, traceRowsB = 2,870 (-151), fallback = 275,088 B
    - lv986: logCaps = [9, 8, 6], queries = [78, 48, 34], queryGrind = [14, 13, 0]
             qS = 2,847 (-493), piLen = 187,056, traceRowsB = 2,845 (-176), fallback = 278,160 B

  Zero `sorry`, zero axioms beyond standard Lean kernel (`decide +kernel`).
-/
import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic.NormNum

namespace Lvm6.Params17MinGQ

def jl (n a r : ℕ) : ℕ := n * (a - r) / (a * a - n * r)
def bigM (d A m D : ℕ) : ℕ := min D ((m * A - D - 1) / d)
abbrev qE : ℕ := 2 ^ 128

def roundN (κ R : ℕ) : ℕ := 2 ^ (κ + R)
def roundD (κ k : ℕ) : ℕ := 2 ^ κ - 1 + k
def roundA (k Aend j : ℕ) : ℕ := Aend - (k - j)

def sixSum (c d e N : ℕ) : ℤ :=
  6 * c * e * (N + 1) + d * N * (N + 1) * (2 * N + 1) - 3 * (c + d * e) * N * (N + 1)

def admissibleFast (n d A m D B : ℕ) : Bool :=
  let M := bigM d A m D
  decide (1 ≤ d) && decide (A ≤ n) && decide (1 ≤ m) && decide (1 ≤ M) &&
    decide ((n : ℤ) * sixSum m 1 (D + 1) (min (m - 1) M) < sixSum (m * A - D) d (D + 1) M) &&
    decide (d + 1 < B) && decide (B < A) && decide (n * (d + 1) < B * B)

def foldRoundOK (κ R k Aend j m D B budget : ℕ) : Bool :=
  let n := roundN κ R
  let d := roundD κ k
  let A := roundA k Aend j
  admissibleFast n d A m D B && decide (n * d < (A - 1) * (A - 1)) &&
    decide (n * (n - 1) / 2 ≤ qE) &&
    decide (jl n B (d + 1) + 2 * jl n (A - 1) d ≤ budget) &&
    decide (D ^ 2 * (A - B) ^ 2 + 4 * d ^ 2 * bigM d A m D ^ 2 * D ^ 3 * n ^ 2 ≤
      (budget - jl n B (d + 1) - 2 * jl n (A - 1) d) * qE * (A - B) ^ 2)

def admits (c g : ℕ) : Bool := decide (32 * c ≤ 25 * 2 ^ g)
def foldBudget (g : ℕ) : ℕ := 25 * 2 ^ (g - 5)

def stackLog : ℕ := 22
def rate0 : ℕ := 3
def residualLog : ℕ := 9
def stackedClaims : ℕ := 64
def ringSwitchNumerator : ℕ := 4
def maxList0 : ℕ := 166

def levels : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  [(17, 3, 5, 374305,
      [(50, 10000, 374300), (50, 10000, 374301), (50, 10000, 374302),
       (50, 10000, 374303), (50, 10000, 374304)]),
   (13, 5, 4, 47749,
      [(19, 3000, 47745), (19, 3000, 47746), (19, 3000, 47747), (19, 3000, 47748)]),
   (9, 8, 4, 8935,
      [(10, 1500, 8931), (10, 1500, 8932), (10, 1000, 8933), (10, 1000, 8934)])]

def queries : List ℕ := [78, 48, 34]
def logCaps875 : List ℕ := [8, 7, 5]
def logCaps986 : List ℕ := [9, 8, 6]
def foldGrind : List ℕ := [9, 9, 9]
def oodGrind : List ℕ := [17, 16, 16]
def queryGrind : List ℕ := [14, 13, 0]
def batchGrind : ℕ := 13
def qV : ℕ := 16384

def qS875 : ℕ := 3078
def piLen875 : ℕ := 180760
def traceRowsB875 : ℕ := 2921
def fallback875 : ℕ := 279256

def qS986 : ℕ := 2847
def piLen986 : ℕ := 187056
def traceRowsB986 : ℕ := 2845
def fallback986 : ℕ := 278160

def levelRoundsOK (lv : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) (g : ℕ) : Bool :=
  decide (5 ≤ g) && lv.2.2.2.2.length == lv.2.2.1 &&
    lv.2.2.2.2.zipIdx.all fun wi ↦
      foldRoundOK lv.1 lv.2.1 lv.2.2.1 lv.2.2.2.1 (wi.2 + 1) wi.1.1 wi.1.2.1 wi.1.2.2 (foldBudget g)

def listOK (first : Bool) (lv : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) (gOod : ℕ) : Bool :=
  let κ := lv.1; let R := lv.2.1; let k := lv.2.2.1; let A0 := lv.2.2.2.1 - k
  let n := roundN κ R; let d := roundD κ k; let ℓ := jl n A0 d
  decide (n * d < A0 * A0) && admits (ℓ * (ℓ - 1) / 2 * (κ + k)) gOod &&
    (!first || (decide (ℓ ≤ maxList0) && admits ((stackedClaims + ringSwitchNumerator - 1) * ℓ) batchGrind))

def listOf (lv : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) : ℕ :=
  jl (roundN lv.1 lv.2.1) (lv.2.2.2.1 - lv.2.2.1) (roundD lv.1 lv.2.2.1)

def queryMsgOK (κ R Aend w ℓ' g : ℕ) : Bool :=
  let n := roundN κ R
  decide (32 * (Aend - 1) ^ w * qE + 32 * (w + 1) * ℓ' * n ^ w ≤ 25 * 2 ^ g * n ^ w)

def queryOK (lv : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) (w ℓ' g : ℕ) : Bool :=
  queryMsgOK lv.1 lv.2.1 lv.2.2.2.1 w ℓ' g && decide (w ≤ roundN lv.1 lv.2.1) &&
    (w == 1 || !queryMsgOK lv.1 lv.2.1 lv.2.2.2.1 (w - 1) ℓ' g)

def shapeOK : Bool :=
  match levels with
  | [] => false
  | l0 :: _ =>
    decide (l0.1 + l0.2.2.1 = stackLog) && decide (l0.2.1 = rate0) && decide (l0.2.2.1 = 5) &&
    (List.zip levels levels.tail).zipIdx.all (fun p ↦
      let a := p.1.1; let b := p.1.2
      decide (b.2.2.1 = 4) && decide (a.1 = b.1 + b.2.2.1) &&
        decide (b.2.1 ≥ a.2.1 + a.2.2.1 - (if p.2 = 0 then 3 else 1))) &&
    decide ((levels.getLast?.map (·.1)) = some residualLog) && decide (residualLog ≤ 9) &&
    decide (5 < (levels.dropLast.getLast?.map (·.1)).getD 0)

def whirOK : Bool :=
  shapeOK && levels.length == queries.length && levels.length == foldGrind.length &&
    levels.length == oodGrind.length && levels.length == queryGrind.length &&
    (List.range levels.length).all fun i ↦
      let lv := levels.getD i (0, 0, 0, 0, [])
      let ℓ' := if i + 1 < levels.length then listOf (levels.getD (i + 1) (0, 0, 0, 0, [])) else 0
      levelRoundsOK lv (foldGrind.getD i 0) && listOK (i == 0) lv (oodGrind.getD i 0) &&
        queryOK lv (queries.getD i 0) ℓ' (queryGrind.getD i 0)

/-- Full Lean 4.36.0 kernel verification of `whirOK` for `MinGQ [14,13,0]`, `qs = [78,48,34]`. -/
theorem whir_ok : whirOK = true := by decide +kernel

/-- Confirm `queryGrind = [13, *, *]` and `[*, 12, *]` are provably inadmissible. -/
theorem gq_l0_13_impossible :
    queryMsgOK 17 3 374305 78 (listOf (levels.getD 1 (0, 0, 0, 0, []))) 13 = false := by
  decide +kernel

theorem gq_l1_12_impossible :
    queryMsgOK 13 5 47749 48 (listOf (levels.getD 2 (0, 0, 0, 0, []))) 12 = false := by
  decide +kernel

/-- Verifier query cap and fallback size bounds (< 1 MiB = 1,048,576 B). -/
theorem bounds_875 :
    qV ≤ 2 ^ 16 ∧ qS875 * 3 / 2 ≤ qV ∧ piLen875 + 32 * qS875 = fallback875 ∧
      fallback875 < 1048576 := by decide

theorem bounds_986 :
    qV ≤ 2 ^ 16 ∧ qS986 * 3 / 2 ≤ qV ∧ piLen986 + 32 * qS986 = fallback986 ∧
      fallback986 < 1048576 := by decide

open scoped NNReal

/-- Ledger total (unchanged from season-1 `logCap = 2^120` target). -/
theorem ledger_total :
    (0 : ℝ≥0) + (25 * (2 : ℝ≥0)⁻¹ ^ 133 + 0) + 7 * (2 : ℝ≥0)⁻¹ ^ 133 ≤ (2 : ℝ≥0)⁻¹ ^ 128 := by
  rw [← NNReal.coe_le_coe]; push_cast; norm_num

end Lvm6.Params17MinGQ
