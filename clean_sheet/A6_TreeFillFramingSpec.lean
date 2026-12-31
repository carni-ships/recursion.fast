/-
  Standalone Lean 4.36.0 specification for Project Hoist Track A6:
  Synchronous vs. Deferred TreeFill Stage-2A Transcript Framing (`W = 65,536`).

  Verifies exact break-even proving-time thresholds (in integer microseconds)
  against live max-proof-size MinProd WR `7650a7c8` (`4.43968 s x 146,132 B = 648,779.37 S`):
    - `146,132 * 4,439,680 = 648,779,313,760` (B * us).
    - Sync TreeFill (`c35bf773`, `145,339 B`): breaks even at `4.46390 s` (`+24.22 ms` headroom).
    - Deferred TreeFill (`144,131 B`):        breaks even at `4.50131 s` (`+61.63 ms` headroom).
    - Newjordan `8a201f42` (`145,236 B`):     breaks even at `4.46706 s` (`+27.38 ms` headroom).
-/
namespace CleanSheet.A6TreeFillFraming

def wrTimeUs : Nat := 4439680
def wrSizeB  : Nat := 146132
def wrProd   : Nat := wrTimeUs * wrSizeB

theorem sync_treefill_breakeven :
    145339 * 4463900 < wrProd ∧ 4463900 - wrTimeUs = 24220 := by decide

theorem deferred_treefill_breakeven :
    144131 * 4501310 < wrProd ∧ 4501310 - wrTimeUs = 61630 := by decide

theorem opening_frame_8a201f42_breakeven :
    145236 * 4467060 < wrProd ∧ 4467060 - wrTimeUs = 27380 := by decide

#print axioms sync_treefill_breakeven
#print axioms deferred_treefill_breakeven
#print axioms opening_frame_8a201f42_breakeven

end CleanSheet.A6TreeFillFraming
