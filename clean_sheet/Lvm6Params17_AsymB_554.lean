import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic.NormNum

namespace Lvm6.Params17_AsymB_554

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
def rate0 : ℕ := 7
def residualLog : ℕ := 9
def leaf0Lanes : ℕ := 27
def stackedClaims : ℕ := 64
def ringSwitchNumerator : ℕ := 4
def maxList0 : ℕ := 166

def levels : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  [(17, 7, 5, 1565162, [(10, 2000, 1565157), (10, 2000, 1565158), (10, 2000, 1565159), (10, 2000, 1565160), (10, 2000, 1565161)]),
    (13, 11, 4, 489627, [(4, 1000, 489623), (4, 1000, 489624), (4, 1000, 489625), (4, 1000, 489626)]),
    (9, 14, 4, 126882, [(3, 500, 126878), (3, 500, 126879), (3, 500, 126880), (3, 500, 126881)])]

def queries : List ℕ := [32, 22, 19]
def logCaps : List ℕ := [5, 5, 4]
def foldGrind : List ℕ := [9, 9, 9]
def oodGrind : List ℕ := [17, 16, 16]
def foldGrindAt (i : ℕ) : ℕ := if i ≤ 2 then 9 else 10
def midOodGrind (i : ℕ) : ℕ := if i ≤ 1 then 16 else if i = 3 then 17 else 18
def queryGrind : List ℕ := [19, 18, 16]
def batchGrind : ℕ := 13
def qV : ℕ := 16384
def qS : ℕ := 2497

def groups : List (ℕ × ℕ) :=
  [(17, 5), (1, 1), (6, 3), (46, 6), (3, 2), (3, 2), (2, 2), (2, 2), (2, 2), (1, 1), (8, 4), (46, 6), (3, 2), (3, 2), (2, 2), (2, 2), (2, 2), (1, 1), (2, 2), (1, 1), (2, 2), (3, 2), (8, 4), (2, 2), (2, 2), (1, 1), (45, 6), (32768, 16), (2, 2), (5, 3), (2, 2), (4, 3), (2, 2), (4, 3), (2, 2)]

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

def groupsOK : Bool := groups.all fun cg ↦ admits cg.1 cg.2

theorem whir_ok : whirOK = true := by decide +kernel
theorem groups_ok : groupsOK = true := by decide +kernel
theorem qV_ok : qV ≤ 2 ^ 16 ∧ qS * 3 / 2 ≤ qV := by decide

open scoped NNReal

theorem group_le_εI {c g : ℕ} (h : admits c g = true) :
    (c : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (128 + g) ≤ 25 * (2 : ℝ≥0)⁻¹ ^ 133 := by
  have h' : 32 * c ≤ 25 * 2 ^ g := of_decide_eq_true h
  have h2 : ((32 * c : ℕ) : ℝ≥0) ≤ ((25 * 2 ^ g : ℕ) : ℝ≥0) := by exact_mod_cast h'
  push_cast at h2
  have hp : (0 : ℝ≥0) < (2 : ℝ≥0) ^ (133 + g) := pow_pos (by norm_num) _
  rw [← mul_le_mul_iff_of_pos_right hp]
  have hx : ∀ e : ℕ, (2 : ℝ≥0)⁻¹ ^ e * 2 ^ e = 1 := fun e ↦ by
    rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
  have h32 : (2 : ℝ≥0) ^ (133 + g) = 32 * 2 ^ (128 + g) := by
    rw [show 133 + g = 5 + (128 + g) by omega, pow_add]; norm_num
  have e1 : (c : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (128 + g) * 2 ^ (133 + g) = 32 * c := by
    rw [h32]
    calc (c : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (128 + g) * (32 * 2 ^ (128 + g))
        = 32 * c * ((2 : ℝ≥0)⁻¹ ^ (128 + g) * 2 ^ (128 + g)) := by ring
      _ = 32 * c := by rw [hx, mul_one]
  have e2 : 25 * (2 : ℝ≥0)⁻¹ ^ 133 * 2 ^ (133 + g) = 25 * 2 ^ g := by
    rw [pow_add]
    calc 25 * (2 : ℝ≥0)⁻¹ ^ 133 * (2 ^ 133 * 2 ^ g)
        = 25 * 2 ^ g * ((2 : ℝ≥0)⁻¹ ^ 133 * 2 ^ 133) := by ring
      _ = 25 * 2 ^ g := by rw [hx, mul_one]
  rw [e1, e2]
  exact h2

theorem ledger_total :
    (0 : ℝ≥0) + (25 * (2 : ℝ≥0)⁻¹ ^ 133 + 0) + 7 * (2 : ℝ≥0)⁻¹ ^ 133 ≤ (2 : ℝ≥0)⁻¹ ^ 128 := by
  rw [← NNReal.coe_le_coe]; push_cast; norm_num

end Lvm6.Params17_AsymB_554
