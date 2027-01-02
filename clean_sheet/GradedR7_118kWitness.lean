-- Standalone Lean v4.36.0 kernel-verified byte-budget witness for applying
-- nibble-graded Merkle label truncation (`248..228` bits, `mchg`-style) onto
-- `GumbiiDigital`'s `31a04787` `rate0 = 7` H(0) floor (`120,960 B`, `79` openings,
-- `paths = [19, 18, 18]`, currently using flat `252`-bit `SmallCapsH` labels).
--
-- Also compares the exact `rate0 = 6` bridge (`Rs = [6,8,11]`, `88` openings,
-- `125,540 B`) against `rate0 = 5` (`105` openings) and `rate0 = 7` (`79` openings).
--
-- Run standalone: `lean clean_sheet/GradedR7_118kWitness.lean`

namespace GradedR7_118kWitness

def r7_queries : List Nat := [32, 26, 21]
def r7_paths   : List Nat := [19, 18, 18]
def r7_base_bytes : Nat := 120960
def r7_short_front : Nat := 60640
def r7_payload_cap : Nat := 60320

-- Flat 252-bit SmallCapsH label budget across all 3 trees
def flat_bits_per_node : Nat := 252

-- Exact total sibling nodes opened per step before prefix sharing
def total_nodes : Nat :=
  (r7_queries.zip r7_paths).foldl (fun acc (q, p) => acc + q * p) 0

theorem r7_total_nodes_exact : total_nodes = 1454 := by decide
theorem r7_budget_split_exact : r7_short_front + r7_payload_cap = r7_base_bytes := by decide

-- Conservative nibble-graded width schedules (matching depths 19, 18, 18)
-- Top depths stay 248b; lower depths step down by 4b nibbles to 228b (L0/L1/L2)
def r7_graded_L0 : List Nat :=
  [248, 248, 248, 248, 248, 248, 244, 240, 240, 240, 236, 236, 236, 236, 232, 232, 232, 228, 228]
def r7_graded_L1 : List Nat :=
  [248, 248, 248, 248, 248, 248, 244, 240, 240, 240, 236, 236, 236, 232, 232, 232, 228, 228]
def r7_graded_L2 : List Nat :=
  [248, 248, 248, 248, 248, 248, 248, 244, 240, 240, 240, 236, 236, 236, 232, 232, 228, 228]

theorem graded_lengths_match_paths :
    r7_graded_L0.length = 19 ∧ r7_graded_L1.length = 18 ∧ r7_graded_L2.length = 18 := by decide

def bitsSaved (widths : List Nat) : Nat :=
  widths.foldl (fun acc w => acc + (flat_bits_per_node - w)) 0

-- Exact bits saved per full opening at each level
theorem bits_saved_per_opening :
    bitsSaved r7_graded_L0 = 240 ∧
    bitsSaved r7_graded_L1 = 224 ∧
    bitsSaved r7_graded_L2 = 208 := by decide

-- Unshared total bit savings = sum(q_i * bitsSaved_i)
def total_bits_saved_unshared : Nat :=
  32 * bitsSaved r7_graded_L0 + 26 * bitsSaved r7_graded_L1 + 21 * bitsSaved r7_graded_L2

def total_bytes_saved_unshared : Nat := total_bits_saved_unshared / 8

theorem r7_unshared_savings_exact :
    total_bits_saved_unshared = 17872 ∧ total_bytes_saved_unshared = 2234 := by decide

-- Conservative 75%-unique-node factor (accounting for shared top-level Merkle siblings)
def total_bytes_saved_shared_75pct : Nat := (total_bytes_saved_unshared * 3) / 4

theorem r7_shared_75pct_savings :
    total_bytes_saved_shared_75pct = 1675 ∧
    r7_base_bytes - total_bytes_saved_shared_75pct = 119285 := by decide

-- Compare rate0 = 6 (88 openings, 125,540 B) vs rate0 = 7 (79 openings, 120,960 B)
-- rate0 = 6 saves half the FFT/Merkle commitment domain for only +4,580 B!
def r6_base_bytes : Nat := 125540
theorem r6_vs_r7_delta :
    r6_base_bytes - r7_base_bytes = 4580 := by decide

end GradedR7_118kWitness
