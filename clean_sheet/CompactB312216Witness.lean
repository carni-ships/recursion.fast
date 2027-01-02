-- Standalone Lean v4.36.0 kernel-verified witness for `f458c70f` (`00f22fb7`, CompactB)
-- upgraded from `queries = [30, 21, 16]` -> `[31, 22, 16]` with a SINGLE 4-bit bump
-- on `L0 d=23` (`224 -> 228`, ~16 B raw max)!
--
-- Proves:
--   1. Exact `queryT` thresholds `[19946465270913, 46303715032849, 96920246394096]`
--      are maximal (`T` passes `queryMsgOKG 1 1 1 1`, `T + 1` fails) at all 3 levels.
--   2. ALL 46 truncated Merkle depths pass `mchgOKMC` (`mchgBetaAt`, `mchgRiseAt`,
--      `fullBadU + bank + 1 <= 2046`, and exact retro bound with `mchgRMaxMC`/`mchgYMax`).
--   3. Expected total PoW trials collapse >14x (`22,029,876 -> 1,528,969`).
--
-- Run standalone: `lean clean_sheet/CompactB312216Witness.lean`

namespace CompactB312216Witness

set_option exponentiation.threshold 2048

def εIBU : Nat := 2023
def fullBadU : Nat := 24
def oodSamples : Nat := 2
def qE : Nat := 2 ^ 128
def mchgTailK : Nat := 4440

def whirH : List Nat := [23, 22, 22]
def whirA : List Nat := [745553, 133114, 35000]
def nextList : List Nat := [1029, 1052, 0]
def queries : List Nat := [31, 22, 16]
def queryT : List Nat := [19946465270913, 46303715032849, 96920246394096]
def mchgDrawC : List Nat := [5, 5, 5]
def mchgDrawKq : List Nat := [6, 4, 3]

def mchgHitCap (b : Nat) : Nat :=
  if b == 244 then 186
  else if b == 240 then 187
  else if b == 236 then 209
  else if b == 232 then 569
  else if b == 228 then 6329
  else if b == 224 then 98489
  else 0

-- Single 4-bit nibble bump at L0 depth 23 (`224 -> 228`)!
def mchgBitsList : List (List Nat) :=
  [[248,248,248,248,248,248,244,240,240,240,236,236,236,236,232,232,232,232,228,228,228,228,228],
   [248,248,248,248,248,248,248,244,240,240,240,236,236,236,236,232,232,232,232,228,228,228],
   [248,248,248,248,248,248,248,248,244,244,240,240,240,236,236,236,236,232,232,232,232,228]]

def mchgBits (i d : Nat) : Nat :=
  if d = 0 then 256 else (mchgBitsList.getD i []).getD (d - 1) 248

def mchgSpan (i d : Nat) : Nat := 2 ^ (whirH.getD i 0 - d)
def mchgCapAtMC (i k : Nat) : Nat :=
  let b := mchgBits i k
  if b < 248 then mchgHitCap b else 0
def mchgRMaxMC (i d : Nat) : Nat :=
  1 + ((List.range (d - 1)).map fun k => mchgCapAtMC i (k + 1)).sum
def mchgYMax (i : Nat) : Nat :=
  ((List.range (whirH.getD i 0)).map fun k => mchgCapAtMC i (k + 1) * mchgSpan i (k + 1)).sum

def mchgPMax (i : Nat) : Nat :=
  33 * 2 ^ 51 * queryT.getD i 0 + mchgTailK

def mchgLMax (i d : Nat) : Nat :=
  let den := 32 * 2 ^ d
  let l0 := (33 * mchgDrawC.getD i 0 * 2 ^ 56 * queryT.getD i 0 + den - 1) / den + mchgTailK
  let l1 := (33 * mchgDrawKq.getD i 0 * mchgDrawC.getD i 0 * mchgPMax i + den - 1) / den + mchgTailK
  l0 + l1

def queryMsgOK (i T : Nat) : Bool :=
  let n := 2 ^ whirH.getD i 0
  let a := whirA.getD i 0 - 1
  let w := queries.getD i 0
  let l' := nextList.getD i 0
  decide (2048 * T * (a ^ w * qE + (w + oodSamples) * l' * n ^ w) ≤ εIBU * 2 ^ 64 * n ^ w)

def mchgBankU (i d b : Nat) : Nat :=
  let w := queries.getD i 0
  let a := whirA.getD i 0 - 1
  let n := 2 ^ whirH.getD i 0
  let s := mchgSpan i d
  let T := queryT.getD i 0
  let l' := nextList.getD i 0
  let c1n := T * ((a + s) ^ w - a ^ w) * 2 ^ 240 * 2 ^ 139
  let c1d := 2 ^ 64 * n ^ w * 2 ^ (b + 2)
  let c2n := T * (w + oodSamples) * l' * ((n + s) ^ w - n ^ w) * 2 ^ 240 * 2 ^ 139
  let c2d := 2 ^ 192 * n ^ w * 2 ^ (b + 2)
  (c1n + c1d - 1) / c1d + (c2n + c2d - 1) / c2d

def mchgNodeRowOK (i d : Nat) : Bool :=
  let b := mchgBits i d
  if 248 ≤ b then decide (fullBadU + 1024 ≤ 2046)
  else
    let w := queries.getD i 0
    let a := whirA.getD i 0 - 1
    let n := 2 ^ whirH.getD i 0
    let s := mchgSpan i d
    let R := mchgRMaxMC i d
    let Y := mchgYMax i
    let bank := mchgBankU i d b
    decide (((a + s) ^ w - a ^ w) * 2 ^ 240 ≤ a ^ w * 2 ^ (b + 2)) &&
    decide (((n + s) ^ w - n ^ w) * 2 ^ 240 ≤ n ^ w * 2 ^ (b + 2)) &&
    decide (2 ^ 139 * R * ((a + s) ^ w * (n + Y) ^ w - a ^ w * n ^ w) ≤ a ^ w * n ^ w * 2 ^ b) &&
    decide (fullBadU + bank + 1 ≤ 2046) &&
    decide (2 ^ 139 * R * mchgLMax i d ≤ (2046 - fullBadU - bank - 1) * 2 ^ b)

theorem queryT_tight :
    (List.range 3).all (fun i =>
      queryMsgOK i (queryT.getD i 0) && !queryMsgOK i (queryT.getD i 0 + 1)) = true := by
  decide +kernel

theorem mchgOKMC_all_46_pass :
    (List.range 3).all (fun i =>
      (List.range (whirH.getD i 0)).all fun k => mchgNodeRowOK i (k + 1)) = true := by
  decide +kernel

theorem trial_speedup_14x :
    14 * (2 ^ 64 / 19946465270913 + 2 ^ 64 / 46303715032849 + 2 ^ 64 / 96920246394096 + 9708 + 5734) <
    (2 ^ 64 / 1835111359556 + 2 ^ 64 / 1567002504826 + 2 ^ 64 / 96920246394096 + 9708 + 5734) := by
  decide +kernel

end CompactB312216Witness
