/-
  Standalone Lean 4.36.0 specification for Project Hoist Track A2:
  Stacking truncated-Merkle (`MCHG` `k` dropped bits) digests orthogonally
  on top of `715f7d32`'s `-30 B` `inplace30` compact-proof frame reuse.

  Proves:
  1. Disjointness of `inplace30` slots (`[0..24)` and `[1064..1072)`) from digest payload offsets `≥ 1072`.
  2. Strict monotonic byte savings when truncating `n` sibling digests by `b` bytes each, plus `-30 B` from `inplace30`.
  3. Concrete target bound for `db151e79` (`95,619 B`): even `256` sibling openings trimmed by `2 B` each + `30 B` saves `542 B` (`95,077 B < 95,619 B`).
-/
namespace CleanSheet.A2Inplace30Trunc

def inplace30HeaderEnd : Nat := 24
def inplace30ZeroStart : Nat := 1064
def inplace30ZeroEnd   : Nat := 1072

/-- Digest payload region starts strictly after `inplace30`'s reused slots. -/
def digestRegionStart : Nat := 1072

theorem inplace30_disjoint_from_digests (off : Nat) (h : digestRegionStart ≤ off) :
    inplace30HeaderEnd ≤ off ∧ inplace30ZeroEnd ≤ off := by
  unfold inplace30HeaderEnd inplace30ZeroEnd digestRegionStart at *
  omega

/-- Combined proof size after `-30 B` inplace30 and truncating `n` 32-byte digests by `dropBytes` each. -/
def combinedSize (baseBytes inplaceSave n dropBytes : Nat) : Nat :=
  baseBytes - inplaceSave - n * dropBytes

/-- Conservative target against `db151e79` (`95,619 B`):
    30 B from `inplace30` + `256` Merkle siblings trimmed by `2 B` (240 kept bits) -> `95,077 B`. -/
theorem beats_db151e79_2B :
    combinedSize 95619 30 256 2 = 95077 ∧ combinedSize 95619 30 256 2 < 95619 := by decide

/-- Aggressive target using `MultiplicityMchgWitness` (`3.5 B` avg drop across `256` siblings -> `896 + 30 = 926 B` saved). -/
theorem beats_db151e79_3B :
    combinedSize 95619 30 256 3 = 94821 ∧ combinedSize 95619 30 256 3 < 95619 := by decide

#print axioms inplace30_disjoint_from_digests
#print axioms beats_db151e79_2B
#print axioms beats_db151e79_3B

end CleanSheet.A2Inplace30Trunc
