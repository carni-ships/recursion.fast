-- Kernel-verified Lean 4.36.0 witness for the EXACT tight 1-bit `0xC0..0xFF`
-- graded MCHG boundaries under `Lvm6Params17BS.mchgDepthOKL`'s `g_0 ≤ 2^-30` gate
-- at `logCap = 2^120`:
--   2^(240 * C + 30) <= C! * 2^(C * (kept_bits + 1))
--
-- Exact tightest legal widths proved below:
--   C = 2  -> 254 bits (drops  2)   [253 fails]
--   C = 3  -> 249 bits (drops  7)   [248 fails]
--   C = 4  -> 246 bits (drops 10)   [245 fails]   (+2 free bits over byte-aligned 248b!)
--   C = 5  -> 244 bits (drops 12)   [243 fails]   (+4 free bits over byte-aligned 248b!)
--   C = 6  -> 243 bits (drops 13)   [242 fails]
--   C = 8  -> 241 bits (drops 15)   [240 fails]
--   C = 10 -> 240 bits (drops 16)   [239 fails]
--
-- Run standalone: `lean clean_sheet/Graded248240Witness.lean`

namespace Graded248240Witness

def factNat : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

def g0OK (kept C : Nat) : Bool :=
  decide (2 ≤ C) && decide (2 ^ (240 * C + 30) ≤ factNat C * 2 ^ (C * (kept + 1)))

def deltaA (H : Nat) (cOfDepth : Nat → Nat) : Nat :=
  (List.range H).foldl (fun acc i =>
    let d := i + 1
    acc + (cOfDepth d - 1) * (2 ^ (H - d))) 0

theorem tight_boundaries :
    g0OK 254 2 = true ∧ g0OK 253 2 = false ∧
    g0OK 249 3 = true ∧ g0OK 248 3 = false ∧
    g0OK 246 4 = true ∧ g0OK 245 4 = false ∧
    g0OK 244 5 = true ∧ g0OK 243 5 = false ∧
    g0OK 243 6 = true ∧ g0OK 242 6 = false ∧
    g0OK 241 8 = true ∧ g0OK 240 8 = false ∧
    g0OK 240 10 = true ∧ g0OK 239 10 = false := by
  decide +kernel

def cGrad22 (d : Nat) : Nat :=
  if d = 1 then 1
  else if d ≤ 14 then 4
  else if d ≤ 20 then 5
  else 10

theorem cGrad22_deltaA_bound :
    deltaA 22 cGrad22 < 2 ^ 22 * 4 := by
  decide +kernel

end Graded248240Witness
