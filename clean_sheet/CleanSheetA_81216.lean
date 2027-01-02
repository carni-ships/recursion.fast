-- Clean-Sheet A (`8-12-16` Additive-NTT WHIR, `58` openings = `26 + 18 + 14`)
-- Built on `01a36606` (`Lvm6FormatP17`, `treeNoRmfe = true`, `Mask26`, `rowW0 = 33`, `finalLen = 261`).
import Lvm6Format
import Lvm6FormatP17

set_option autoImplicit false

namespace Lvm6.CleanSheetA

open Lvm6 RecursionFast LeanVM.Parameters

private def levels81216 : List Level := [
  ⟨25, 1, 208, 26, 5, 11, 21, 24⟩,
  ⟨25, 1, 256, 18, 4, 12, 22, 21⟩,
  ⟨24, 1, 512, 14, 5, 12, 22, 19⟩
]

private def base81216 : Shape := { P17 with
  levels := levels81216
  treeNoRmfe := true
  rowW0 := 33
}

def P17_81216 : Shape := { base81216 with
  qS := qSOf base81216
  piLen := piLenOf base81216
}

#eval (qSOf P17_81216, piLenOf P17_81216, shapeOK P17_81216, stackOK P17_81216, fsLenOK P17_81216)

theorem shapeOK_81216 : shapeOK P17_81216 = true := by decide +kernel
theorem stackOK_81216 : stackOK P17_81216 = true := by decide +kernel
theorem fsLenOK_81216 : fsLenOK P17_81216 = true := by decide +kernel

end Lvm6.CleanSheetA
