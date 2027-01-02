-- Standalone Lean v4.36.0 kernel-verified witness for `Compact52` `(23, 16, 13)`
-- with `blocks = (5, 4, 3)` (`schedule.length = 360`), `w = (27, 23, 26)`, `bits = 1144`.
--
-- Checks ALL 3 exact `CombinedCert` / `BalancedProof0` budget inequalities plus
-- `OpeningDraw.frozen`'s `(∑ i, used l i) = draws l` on `blocks = (5, 4, 3)`.
--
-- Run standalone: `lean clean_sheet/Compact52ExactBudgetWitness.lean`

namespace Compact52ExactBudgetWitness

set_option exponentiation.threshold 2048

def height (l : Fin 3) : Nat := if l = 0 then 23 else 22
def rounds (l : Fin 3) : Nat := if l = 0 then 6 else 4
def agreementFloor (l : Fin 3) : Nat := if l = 0 then 252000 else if l = 1 then 23500 else 2080
def ceilingRows (l : Fin 3) : Nat := agreementFloor l + rounds l + 14
def glue (l : Fin 3) : Nat := if l = 0 then 66 else if l = 1 then 48 else 0

def draws (l : Fin 3) : Nat := if l = 0 then 23 else if l = 1 then 16 else 13
def blocks (l : Fin 3) : Nat := if l = 0 then 5 else if l = 1 then 4 else 3
def threshold (l : Fin 3) : Nat :=
  if l = 0 then 640000000000000
  else if l = 1 then 1200000000000000
  else 3456000000000000

def used (l : Fin 3) (i : Nat) : Nat := min 5 (draws l - 5 * i)

/-- Exact `OpeningDraw.frozen` check on `blocks = (5, 4, 3)` (`360`-message schedule). -/
theorem frozen_compact52 (l : Fin 3) :
    128 / height l = 5 ∧ height l ≤ 23 ∧ 0 < blocks l ∧
    0 < threshold l ∧
    ((List.range (blocks l)).map (used l)).sum = draws l := by
  have h : l = 0 ∨ l = 1 ∨ l = 2 := by
    match l with
    | ⟨0, _⟩ => exact Or.inl rfl
    | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
    | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)
  rcases h with rfl | rfl | rfl <;> decide +kernel

/-- Exact `CombinedCert.frozen_budget` (line 18168): `≤ 2022 / 2^139`. -/
theorem frozen_budget_2022 (l : Fin 3) :
    threshold l * ((ceilingRows l) ^ draws l * 2 ^ 128 + glue l * (2 ^ height l) ^ draws l) * 2 ^ 139 ≤
      2022 * (2 ^ 64 * ((2 ^ height l) ^ draws l * 2 ^ 128)) := by
  have h : l = 0 ∨ l = 1 ∨ l = 2 := by
    match l with
    | ⟨0, _⟩ => exact Or.inl rfl
    | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
    | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)
  rcases h with rfl | rfl | rfl <;> decide +kernel

/-- Exact `CombinedCert` tight 2^-235 budget (line 19396). -/
theorem frozen_budget_235 (l : Fin 3) :
    threshold l * ((ceilingRows l) ^ draws l * 2 ^ 128 + glue l * (2 ^ height l) ^ draws l) * 2 ^ 235 ≤
      160199344603842490614145867579391 * (2 ^ 64 * ((2 ^ height l) ^ draws l * 2 ^ 128)) := by
  have h : l = 0 ∨ l = 1 ∨ l = 2 := by
    match l with
    | ⟨0, _⟩ => exact Or.inl rfl
    | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
    | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)
  rcases h with rfl | rfl | rfl <;> decide +kernel

/-- Exact `BalancedProof0` budget (line 795): `≤ 2021 / 2^139`. -/
theorem bp0_budget_2021 (l : Fin 3) :
    threshold l * (((ceilingRows l - 14)) ^ draws l * 2 ^ 128 + glue l * (2 ^ height l) ^ draws l) * 2 ^ 139 ≤
      2021 * (2 ^ 64 * ((2 ^ height l) ^ draws l * 2 ^ 128)) := by
  have h : l = 0 ∨ l = 1 ∨ l = 2 := by
    match l with
    | ⟨0, _⟩ => exact Or.inl rfl
    | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
    | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)
  rcases h with rfl | rfl | rfl <;> decide +kernel

/-- Total `Compact52` expected trial reduction: `> 10x` fewer expected PoW trials than `feec977e`. -/
theorem compact52_trial_speedup_10x :
    10 * (2 ^ 64 / 640000000000000 + 2 ^ 64 / 1200000000000000 + 2 ^ 64 / 3456000000000000) <
    (2 ^ 64 / 160000000000000 + 2 ^ 64 / 300000000000000 + 2 ^ 64 / 54000000000000) := by
  decide +kernel

end Compact52ExactBudgetWitness
