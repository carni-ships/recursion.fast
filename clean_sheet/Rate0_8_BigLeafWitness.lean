-- Standalone Lean v4.36.0 kernel-verified parameter witness for #4:
-- `rate0 = 8` H(0) Additive-NTT WHIR with **raised leaf-fold exponents**
-- `lvs = [6, 5, 4]` (vs `31a04787`'s `lvs = [5, 4, 3]`).
--
-- Holding `path = ht - lv` flat at `[19, 18, 18]` eliminates the +1 Merkle
-- path-depth penalty when stepping from `rate0 = 7` -> `rate0 = 8`!
--
-- Run standalone: `lean clean_sheet/Rate0_8_BigLeafWitness.lean`

namespace Rate0_8_BigLeafWitness

def r7_R    : List Nat := [7, 9, 12]
def r7_ht   : List Nat := [24, 22, 21]
def r7_lv   : List Nat := [5, 4, 3]
def r7_path : List Nat := [19, 18, 18]
def r7_q    : List Nat := [32, 26, 21]

def r8_R    : List Nat := [8, 10, 13]
def r8_ht   : List Nat := [25, 23, 22]
def r8_lv   : List Nat := [6, 5, 4]
def r8_path : List Nat := [19, 18, 18]

def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

-- Johnson-bound per-level soundness proxy: q * R >= q_r7 * R_r7
def r8_q : List Nat := [ceilDiv (32 * 7) 8, ceilDiv (26 * 9) 10, ceilDiv (21 * 12) 13]

theorem r8_q_exact : r8_q = [28, 24, 20] := by decide

-- Total openings drop from 79 -> 72 (-7 openings, -8.9%)
def sumList (xs : List Nat) : Nat := xs.foldl (· + ·) 0
theorem total_openings : sumList r7_q = 79 ∧ sumList r8_q = 72 := by decide

-- Exact Merkle path depths remain FLAT at [19, 18, 18] (no +1 penalty!)
theorem paths_flat :
    [25 - 6, 23 - 5, 22 - 4] = r7_path ∧ r8_path = r7_path := by decide

-- Soundness proxy holds at every level
theorem r8_preserves_soundness_proxy :
    28 * 8 ≥ 32 * 7 ∧ 24 * 10 ≥ 26 * 9 ∧ 20 * 13 ≥ 21 * 12 := by decide

-- Total Merkle sibling nodes opened per step (before prefix sharing)
def totalNodes (qs ps : List Nat) : Nat :=
  (qs.zip ps).foldl (fun acc (q, p) => acc + q * p) 0

theorem sibling_nodes_drop :
    totalNodes r7_q r7_path = 1454 ∧
    totalNodes r8_q r8_path = 1324 ∧
    totalNodes r7_q r7_path - totalNodes r8_q r8_path = 130 := by decide

-- Uncompressed sibling byte reduction at flat 252b (31.5 B/node)
theorem sibling_bytes_saved_flat252 :
    130 * 252 / 8 = 4095 := by decide

-- Positions per 128-bit digest draw (floor(128 / ht))
theorem positions_per_draw :
    [128 / 25, 128 / 23, 128 / 22] = [5, 5, 5] := by decide

theorem draws_needed :
    [ceilDiv 28 5, ceilDiv 24 5, ceilDiv 20 5] = [6, 5, 4] := by decide

end Rate0_8_BigLeafWitness
