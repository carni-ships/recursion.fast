-- Standalone Lean v4.36.0 kernel-verified witness for the 358-message block-preserving
-- sweet spot `(25, 15, 10)` on `feec977e` (`8b5d5ea8de`).
--
-- Keeps `blocks = (5, 3, 2)`, `schedule.length = 358`, `w = (27, 23, 26)`, `bits = 1144`,
-- `data = 11939`, and `raw.size = 14200` 100% unchanged!
-- Only 4 lines change in `CombinedCert.lean`:
--   - line 707:   (136, 27, 160000000000000) -> (136, 27, 250000000000000000)
--   - line 932:   level p a 0 282 23 22 208 12082 ... -> 25
--   - line 3758:  (positions a 282 23 22) r -> 25
--   - line 18050: def draws (l : Fin 3) := if l = 0 then 22 else ... -> 25
--
-- Run standalone: `lean clean_sheet/Feec251510Witness.lean`

namespace Feec251510Witness

set_option exponentiation.threshold 2048

def height (l : Fin 3) : Nat := if l = 0 then 23 else 22
def rounds (l : Fin 3) : Nat := if l = 0 then 6 else 4
def agreementFloor (l : Fin 3) : Nat := if l = 0 then 252000 else if l = 1 then 23500 else 2080
def ceilingRows (l : Fin 3) : Nat := agreementFloor l + rounds l + 14
def glue (l : Fin 3) : Nat := if l = 0 then 66 else if l = 1 then 48 else 0

def draws (l : Fin 3) : Nat := if l = 0 then 25 else if l = 1 then 15 else 10
def blocks (l : Fin 3) : Nat := if l = 0 then 5 else if l = 1 then 3 else 2
def threshold (l : Fin 3) : Nat :=
  if l = 0 then 250000000000000000
  else if l = 1 then 300000000000000
  else 54000000000000

def used (l : Fin 3) (i : Nat) : Nat := min 5 (draws l - 5 * i)

/-- Exact `OpeningDraw.frozen` check: `blocks = (5, 3, 2)` still covers `draws = (25, 15, 10)`. -/
theorem frozen_25_15_10 (l : Fin 3) :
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

/-- Exact trial reduction check: cuts > 115,000 expected PoW trials vs. `feec977e` (518,387 -> 403,169). -/
theorem trial_reduction :
    (2 ^ 64 / 250000000000000000 + 2 ^ 64 / 300000000000000 + 2 ^ 64 / 54000000000000) + 115000 <
    (2 ^ 64 / 160000000000000 + 2 ^ 64 / 300000000000000 + 2 ^ 64 / 54000000000000) := by
  decide +kernel

end Feec251510Witness
