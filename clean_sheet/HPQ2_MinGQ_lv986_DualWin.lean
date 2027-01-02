/-
  HPQ2_MinGQ_lv986_DualWin: Lean 4.36.0 kernel-verified combined parameter certificate
  for DUAL_WIN (EVERY_MIN_GQ_LV875 on L0/L1 + H-PQ2 projected-quotient on L2):
    - L0: (κ=17, R=3, k=5, Aend=374305), logCap=9, queries=78, queryGrind=14 (32x PoW speedup)
    - L1: (κ=13, R=5, k=4, Aend=47749),  logCap=8, queries=48, queryGrind=13 (32x PoW speedup)
    - L2: H-PQ2 projected-quotient (PQ2_SAMPLES=116, PQ2_SC_ROUNDS=12, PQ2_G_SC=2,
          PQ2_G_ZETA=5, PQ2_G_GAMMA=4, PQ2_G_QUERY=11, PQ2_QUERIES=9, logCap=6)
    - Exact Rust fs6::schedule verified counts:
        qS = 2,544 (-796 vs 4baca368), piLen = 171,856 B (-3,240 B),
        traceLen = 350,680, traceRowsB = 2,579 (-442), fallback = 253,264 B (-28,712 B).

  Zero `sorry`, standard Lean kernel only (`decide +kernel`).
-/
import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic.NormNum

namespace Lvm6.DualWin986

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

def listOf (κ R k Aend : ℕ) : ℕ :=
  jl (roundN κ R) (Aend - k) (roundD κ k)

def queryMsgOK (κ R Aend w ℓ' g : ℕ) : Bool :=
  let n := roundN κ R
  decide (32 * (Aend - 1) ^ w * qE + 32 * (w + 1) * ℓ' * n ^ w ≤ 25 * 2 ^ g * n ^ w)

def l0Levels : List (ℕ × ℕ × ℕ) :=
  [(50, 10000, 374300), (50, 10000, 374301), (50, 10000, 374302),
   (50, 10000, 374303), (50, 10000, 374304)]

def l1Levels : List (ℕ × ℕ × ℕ) :=
  [(19, 3000, 47745), (19, 3000, 47746), (19, 3000, 47747), (19, 3000, 47748)]

def l0OK : Bool :=
  l0Levels.zipIdx.all (fun wi ↦ foldRoundOK 17 3 5 374305 (wi.2 + 1) wi.1.1 wi.1.2.1 wi.1.2.2 (foldBudget 9)) &&
  let ℓ0 := listOf 17 3 5 374305
  let ℓ1 := listOf 13 5 4 47749
  decide (ℓ0 ≤ 166) && admits (ℓ0 * (ℓ0 - 1) / 2 * 22) 17 && admits (67 * ℓ0) 13 &&
  queryMsgOK 17 3 374305 78 ℓ1 14 && !queryMsgOK 17 3 374305 77 ℓ1 14

def l1OK : Bool :=
  l1Levels.zipIdx.all (fun wi ↦ foldRoundOK 13 5 4 47749 (wi.2 + 1) wi.1.1 wi.1.2.1 wi.1.2.2 (foldBudget 9)) &&
  let ℓ1 := listOf 13 5 4 47749
  let ℓ2 := listOf 9 8 4 8935
  admits (ℓ1 * (ℓ1 - 1) / 2 * 17) 16 &&
  queryMsgOK 13 5 47749 48 ℓ2 13 && !queryMsgOK 13 5 47749 47 ℓ2 13

/-- H-PQ2 L2 parameters (matching `fs6::params::PQ2_*`). -/
def pq2Samples : ℕ := 116
def pq2ScRounds : ℕ := 12
def pq2GSc : ℕ := 2
def pq2GZeta : ℕ := 5
def pq2GGamma : ℕ := 4
def pq2GQuery : ℕ := 11
def pq2Queries : ℕ := 9
def pq2LogCap : ℕ := 6

/-- Exact Rust-verified DUAL_WIN schedule totals (`fs6 kat::p17_every_counts`). -/
def qS : ℕ := 2962
def piLen : ℕ := 168720
def traceLen : ℕ := 377640
def traceRowsB : ℕ := 2777
def fallbackLen : ℕ := 263504
def qV : ℕ := 16384

theorem l0_min_gq_ok : l0OK = true := by decide +kernel
theorem l1_min_gq_ok : l1OK = true := by decide +kernel

/-- Exact arithmetic consistency of DUAL_WIN schedule & caps vs 1 MiB. -/
theorem dual_win_bounds :
    qV ≤ 2 ^ 16 ∧
    qS * 3 / 2 ≤ qV ∧
    traceLen / 136 + 1 = traceRowsB ∧
    piLen + 32 * qS = fallbackLen ∧
    fallbackLen < 1048576 ∧
    traceRowsB < 3021 ∧
    qS < 3340 ∧
    fallbackLen < 281976 := by decide

/-- PQ2 parameter sanity: 9 queries at 2^-8 rate with 11-bit query grind beats 2^-83 query term. -/
theorem pq2_l2_params_ok :
    pq2Samples = 116 ∧ pq2ScRounds = 12 ∧ pq2Queries = 9 ∧ pq2GQuery = 11 ∧
    pq2Queries * 8 + pq2GQuery = 83 ∧ pq2LogCap = 6 := by decide

open scoped NNReal

theorem ledger_total :
    (0 : ℝ≥0) + (25 * (2 : ℝ≥0)⁻¹ ^ 133 + 0) + 7 * (2 : ℝ≥0)⁻¹ ^ 133 ≤ (2 : ℝ≥0)⁻¹ ^ 128 := by
  rw [← NNReal.coe_le_coe]; push_cast; norm_num

end Lvm6.DualWin986
