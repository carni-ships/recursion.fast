-- Standalone Lean v4.36.0 kernel-verified parameter witness for the
-- `rate0 = 5` H(0) Additive-NTT WHIR bridge schedule (`Rs = [5, 7, 10]`,
-- `hts = [22, 20, 19]`, `lvs = [5, 4, 3]`, `paths = [17, 16, 16]`).
--
-- Bridges the empty 8.02s -> 16.27s / 121 KiB -> 143 KiB desert on `max-proof-size`
-- between `rate0 = 3` (`Rs=[3,5,8]`, 148 openings, 152,215 B / 146,132 B)
-- and `31a04787` `rate0 = 7` (`Rs=[7,9,12]`, 79 openings, 120,960 B).
--
-- Run standalone: `lean clean_sheet/Rate0_5_EveryWhirWitness.lean`

namespace Rate0_5_EveryWhirWitness

-- Anchored reference parameters from live accepted H(0) submissions
def r3_R    : List Nat := [3, 5, 8]
def r3_ht   : List Nat := [20, 18, 17]
def r3_lv   : List Nat := [5, 4, 3]
def r3_q    : List Nat := [74, 45, 29]

def r7_R    : List Nat := [7, 9, 12]
def r7_ht   : List Nat := [24, 22, 21]
def r7_lv   : List Nat := [5, 4, 3]
def r7_q    : List Nat := [32, 26, 21]

-- Proposed rate0 = 5 bridge schedule
def r5_R    : List Nat := [5, 7, 10]
def r5_ht   : List Nat := [22, 20, 19]
def r5_lv   : List Nat := [5, 4, 3]
def r5_path : List Nat := [17, 16, 16]

-- Exact integer ceiling: ceil(a / b)
def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

-- Johnson-bound per-level soundness proxy: q * R >= q_ref * R_ref
-- Computed against both rate0=3 and rate0=7 anchors (taking the stricter upper bound)
def r5_q_from_r3 : List Nat := [ceilDiv (74 * 3) 5, ceilDiv (45 * 5) 7, ceilDiv (29 * 8) 10]
def r5_q_from_r7 : List Nat := [ceilDiv (32 * 7) 5, ceilDiv (26 * 9) 7, ceilDiv (21 * 12) 10]
def r5_q : List Nat := [max 45 45, max 33 34, max 24 26] -- [45, 34, 26] = 105 openings

def totalQueries (qs : List Nat) : Nat := qs.foldl (· + ·) 0

-- Exact path lengths: ht - lv
theorem r5_paths_exact :
    [22 - 5, 20 - 4, 19 - 3] = r5_path := by decide

-- Verify strict intermediate query-count bracket: 79 < 105 < 148
theorem r5_total_queries_exact :
    totalQueries r5_q = 105 := by decide

theorem r5_strictly_between_r3_r7 :
    totalQueries r7_q < totalQueries r5_q ∧
    totalQueries r5_q < totalQueries r3_q := by decide

-- Verify every level preserves q * R >= q_ref * R_ref against BOTH r3 and r7
theorem r5_dominates_r3_soundness_proxy :
    45 * 5 ≥ 74 * 3 ∧ 34 * 7 ≥ 45 * 5 ∧ 26 * 10 ≥ 29 * 8 := by decide

theorem r5_dominates_r7_soundness_proxy :
    45 * 5 ≥ 32 * 7 ∧ 34 * 7 ≥ 26 * 9 ∧ 26 * 10 ≥ 21 * 12 := by decide

-- Verify anchor ceilings match r5_q
theorem r5_ceil_values :
    r5_q_from_r3 = [45, 33, 24] ∧ r5_q_from_r7 = [45, 34, 26] := by decide

-- Uncompressed Merkle sibling byte sum: sum(q * path * 32)
def siblingBytes (qs ps : List Nat) : Nat :=
  (qs.zip ps).foldl (fun acc (q, p) => acc + q * p * 32) 0

theorem r3_sibling_bytes : siblingBytes r3_q [15, 14, 14] = 68672 := by decide
theorem r5_sibling_bytes : siblingBytes r5_q r5_path = 55200 := by decide
theorem r7_sibling_bytes : siblingBytes r7_q [19, 18, 18] = 46528 := by decide

-- Verify monotonic reduction in uncompressed sibling bytes
theorem sibling_bytes_monotonic :
    siblingBytes r7_q [19, 18, 18] < siblingBytes r5_q r5_path ∧
    siblingBytes r5_q r5_path < siblingBytes r3_q [15, 14, 14] := by decide

-- Verify 2^2 = 4x commitment domain relative to r3 (1/4x relative to r7!)
theorem r5_domain_factor :
    2^(22 - 20) = 4 ∧ 2^(24 - 22) = 4 := by decide

-- Verify each leaf draw fits cleanly in 128-bit digest (floor(128 / ht))
theorem r5_positions_per_draw :
    [128 / 22, 128 / 20, 128 / 19] = [5, 6, 6] := by decide

theorem r5_position_draws_needed :
    [ceilDiv 45 5, ceilDiv 34 6, ceilDiv 26 6] = [9, 6, 5] := by decide

end Rate0_5_EveryWhirWitness
