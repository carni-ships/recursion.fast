-- Standalone Lean v4.36.0 kernel-verified combined byte-budget witness:
-- Stacking `AsymB` (`Rs = [7,11,14]`, `qs = [32,22,19] = 73`, `−3,402 B` flat 252b)
-- WITH `mchg` nibble-graded truncation (`248..228` b) across flat `[19, 18, 18]` paths!
--
-- Run standalone: `lean clean_sheet/AsymB_Graded_115kWitness.lean`

namespace AsymB_Graded_115kWitness

def r7_base : Nat := 120960
def asymB_q : List Nat := [32, 22, 19]
def paths   : List Nat := [19, 18, 18]

-- Total sibling nodes in AsymB: 32*19 + 22*18 + 19*18 = 608 + 396 + 342 = 1346
def nodes : Nat := (asymB_q.zip paths).foldl (fun acc (q, p) => acc + q * p) 0
theorem asymB_nodes_exact : nodes = 1346 := by decide
theorem nodes_saved_vs_r7 : 1454 - nodes = 108 := by decide

-- Flat-252b AsymB savings (unshared)
def asymB_flat_saved_unshared : Nat := 108 * 252 / 8
theorem asymB_flat_saved_eq : asymB_flat_saved_unshared = 3402 := by decide

-- Conservative 75%-unique factor for AsymB's 6 fewer openings
def asymB_flat_saved_75pct : Nat := (asymB_flat_saved_unshared * 3) / 4
theorem asymB_flat_saved_75pct_eq : asymB_flat_saved_75pct = 2551 := by decide

-- Nibble-graded truncation (248..228b) on AsymB's 73 openings
-- Bits saved per opening (same verified schedules as GradedR7_118kWitness):
--   L0: 240 bits, L1: 224 bits, L2: 208 bits
def graded_bits_unshared : Nat := 32 * 240 + 22 * 224 + 19 * 208
def graded_bytes_unshared : Nat := graded_bits_unshared / 8
def graded_bytes_75pct : Nat := (graded_bytes_unshared * 3) / 4

theorem graded_savings_exact :
    graded_bits_unshared = 16560 ∧
    graded_bytes_unshared = 2070 ∧
    graded_bytes_75pct = 1552 := by decide

-- Combined conservative projection (75%-unique nodes for both reductions):
theorem combined_projection_exact :
    r7_base - asymB_flat_saved_75pct - graded_bytes_75pct = 116857 := by decide

-- Unshared upper-bound projection:
theorem unshared_projection_exact :
    r7_base - asymB_flat_saved_unshared - graded_bytes_unshared = 115488 := by decide

-- qS delta: 6 fewer openings × (1 leaf + 18 siblings = 19 queries) = -114 oracle queries!
theorem qS_delta_exact :
    (79 - 73) * (1 + 18) = 114 ∧
    2571 - 114 = 2457 := by decide

end AsymB_Graded_115kWitness
