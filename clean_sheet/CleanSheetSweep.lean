import Lvm6Format
import Lvm6FormatP17

set_option autoImplicit false

namespace Lvm6.CleanSheetSweep
open Lvm6

private def mkS (ls : List Level) : Shape :=
  let b : Shape := { P17 with levels := ls, treeNoRmfe := true, rowW0 := 33 }
  { b with qS := qSOf b, piLen := piLenOf b }

def s_01a  := mkS [⟨24,1,208,30,5,11,21,24⟩, ⟨24,1,256,20,4,12,22,21⟩, ⟨23,1,512,15,5,12,22,19⟩]
def s_81216 := mkS [⟨25,1,208,26,5,11,21,24⟩, ⟨25,1,256,18,4,12,22,21⟩, ⟨24,1,512,14,5,12,22,19⟩]
def s_91317 := mkS [⟨26,1,208,23,5,11,21,24⟩, ⟨26,1,256,16,4,12,22,21⟩, ⟨25,1,512,13,5,12,22,19⟩]
def s_a1418 := mkS [⟨27,1,208,21,5,11,21,24⟩, ⟨27,1,256,14,4,12,22,21⟩, ⟨26,1,512,12,5,12,22,19⟩]
def s_2lv   := mkS [⟨25,1,208,26,5,11,21,24⟩, ⟨25,1,512,18,5,12,22,21⟩]

#eval ("7-11-15 (01a)",   s_01a.qS,   s_01a.piLen,   shapeOK s_01a,   stackOK s_01a,   fsLenOK s_01a)
#eval ("8-12-16 (58 op)", s_81216.qS, s_81216.piLen, shapeOK s_81216, stackOK s_81216, fsLenOK s_81216)
#eval ("9-13-17 (52 op)", s_91317.qS, s_91317.piLen, shapeOK s_91317, stackOK s_91317, fsLenOK s_91317)
#eval ("10-14-18(47 op)", s_a1418.qS, s_a1418.piLen, shapeOK s_a1418, stackOK s_a1418, fsLenOK s_a1418)
#eval ("2-level (44 op)", s_2lv.qS,   s_2lv.piLen,   shapeOK s_2lv,   stackOK s_2lv,   fsLenOK s_2lv)

theorem ok_81216 : shapeOK s_81216 = true ∧ stackOK s_81216 = true ∧ fsLenOK s_81216 = true := by decide +kernel
theorem ok_91317 : shapeOK s_91317 = true ∧ stackOK s_91317 = true ∧ fsLenOK s_91317 = true := by decide +kernel
theorem ok_a1418 : shapeOK s_a1418 = true ∧ stackOK s_a1418 = true ∧ fsLenOK s_a1418 = true := by decide +kernel
end Lvm6.CleanSheetSweep
