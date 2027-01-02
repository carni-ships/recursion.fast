/-
  Exact byte-savings witness for Idea #5 (finalLen compaction on max-proof-size):
  Each E-element (F_{2^128}) occupies 16 bytes.
  Shrinking finalLen from 516 -> 260 -> 132 removes:
    - 516 -> 260: 256 E-elements = 4,096 B
    - 260 -> 132: 128 E-elements = 2,048 B
    - 516 -> 132: 384 E-elements = 6,144 B
  Combined with SmallCapsBitFront + lv=[5,4,4] + PrefixMerkle (clean_sheet/beyond_johnson_table.py):
    - Johnson sharp: ~95,090 - 6,144 - 98 = 88,848 B
    - MCA (R*0.75):  ~78,862 - 6,144 - 98 = 72,620 B
    - Capacity:      ~71,574 - 6,144 - 98 = 65,332 B
-/

namespace CleanSheet.FinalLenDelta

def eBytes : Nat := 16
def finalLen31a : Nat := 516
def finalLenMid : Nat := 260
def finalLenMin : Nat := 132

theorem delta_516_to_260 : (finalLen31a - finalLenMid) * eBytes = 4096 := by decide
theorem delta_260_to_132 : (finalLenMid - finalLenMin) * eBytes = 2048 := by decide
theorem delta_516_to_132 : (finalLen31a - finalLenMin) * eBytes = 6144 := by decide

theorem combined_johnson_sharp : 95090 - 6144 - 98 = 88848 := by decide
theorem combined_mca_075       : 78862 - 6144 - 98 = 72620 := by decide
theorem combined_capacity      : 71574 - 6144 - 98 = 65332 := by decide

end CleanSheet.FinalLenDelta
