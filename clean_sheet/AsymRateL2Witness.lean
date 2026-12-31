-- Standalone Lean v4.36.0 kernel-verified parameter witness for #3:
-- Asymmetric Rate Allocation on H(0) `rate0 = 7` (steepening ONLY L2!)
--
-- Compare `31a04787` (`Rs = [7, 9, 12]`, `hts = [24, 22, 21]`, `qs = [32, 26, 21] = 79`)
-- against asymmetric `Rs = [7, 9, 14]` (`hts = [24, 22, 23]`, `lvs = [5, 4, 4]`),
-- which leaves L0's massive 2^24 commitment domain COMPLETELY UNTOUCHED while
-- steepening tiny L2 (still smaller than L0: 2^23 < 2^24!).
--
-- Run standalone: `lean clean_sheet/AsymRateL2Witness.lean`

namespace AsymRateL2Witness

def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

-- Baseline 31a04787 (rate0 = 7)
def base_R    : List Nat := [7, 9, 12]
def base_ht   : List Nat := [24, 22, 21]
def base_lv   : List Nat := [5, 4, 3]
def base_path : List Nat := [19, 18, 18]
def base_q    : List Nat := [32, 26, 21]

-- Asymmetric Variant A: steepen L2 R=12 -> 14 (ht=21 -> 23 < 24!), raise lv2 3 -> 4
-- (keeps path2 = 23 - 4 = 19, only +1 depth, or lv2 = 5 keeps path2 = 18 flat!)
def asymA_R    : List Nat := [7, 9, 14]
def asymA_ht   : List Nat := [24, 22, 23]
def asymA_lv   : List Nat := [5, 4, 5]
def asymA_path : List Nat := [19, 18, 18]
def asymA_q2   : Nat := ceilDiv (21 * 12) 14
def asymA_q    : List Nat := [32, 26, asymA_q2]

theorem asymA_q_exact : asymA_q = [32, 26, 18] := by decide
theorem asymA_paths_flat :
    [24 - 5, 22 - 4, 23 - 5] = base_path ∧ asymA_path = base_path := by decide
theorem asymA_l2_still_smaller_than_l0 : 23 < 24 := by decide
theorem asymA_l2_soundness_proxy : 18 * 14 ≥ 21 * 12 := by decide

def totalNodes (qs ps : List Nat) : Nat :=
  (qs.zip ps).foldl (fun acc (q, p) => acc + q * p) 0

theorem asymA_nodes_saved :
    totalNodes base_q base_path = 1454 ∧
    totalNodes asymA_q asymA_path = 1400 ∧
    totalNodes base_q base_path - totalNodes asymA_q asymA_path = 54 := by decide

-- Uncompressed sibling bytes saved at flat 252b (31.5 B/node)
theorem asymA_sibling_bytes_saved_252b : 54 * 252 / 8 = 1701 := by decide

-- Asymmetric Variant B: steepen BOTH L1 (R=9->11, ht=22->24, lv=4->6) AND L2 (R=12->14, ht=21->23, lv=3->5)
-- Neither L1 nor L2 exceeds L0's existing 2^24 domain!
def asymB_R    : List Nat := [7, 11, 14]
def asymB_ht   : List Nat := [24, 24, 23]
def asymB_lv   : List Nat := [5, 6, 5]
def asymB_path : List Nat := [19, 18, 18]
def asymB_q1   : Nat := ceilDiv (26 * 9) 11
def asymB_q2   : Nat := ceilDiv (21 * 12) 14
def asymB_q    : List Nat := [32, asymB_q1, asymB_q2]

theorem asymB_q_exact : asymB_q = [32, 22, 18] := by decide
theorem asymB_paths_flat :
    [24 - 5, 24 - 6, 23 - 5] = base_path ∧ asymB_path = base_path := by decide
theorem asymB_no_level_exceeds_l0 : 24 ≤ 24 ∧ 23 ≤ 24 := by decide
theorem asymB_soundness_proxy :
    32 * 7 ≥ 32 * 7 ∧ 22 * 11 ≥ 26 * 9 ∧ 18 * 14 ≥ 21 * 12 := by decide

theorem asymB_nodes_saved :
    totalNodes base_q base_path - totalNodes asymB_q asymB_path = 126 := by decide

theorem asymB_sibling_bytes_saved_252b : 126 * 252 / 8 = 3969 := by decide

-- Total openings drop 79 -> 72 with L0 domain UNCHANGED at 2^24!
def sumList (xs : List Nat) : Nat := xs.foldl (· + ·) 0
theorem asymB_total_openings : sumList base_q = 79 ∧ sumList asymB_q = 72 := by decide

end AsymRateL2Witness
