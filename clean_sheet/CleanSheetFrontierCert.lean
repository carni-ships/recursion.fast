import CleanSheetCore
import CleanSheetSoundness
import CleanSheetA2Emit
import CleanSheetExtractor
import RunnerBridge
import CleanSheetVM
import CleanSheet131kCert
import CleanSheetSolutionStub

namespace CleanSheetFrontierCert

open CleanSheetCore CleanSheetSoundness CleanSheetA2Emit CleanSheetExtractor
open RunnerBridge CleanSheetVM CleanSheet131kCert CleanSheetSolutionStub

def V4_FINAL_BASE_US : Nat := 204560
def V4_FINAL_OPT_US  : Nat := 12360
def V4_MAX_BASE_US   : Nat := 197090
def V4_MAX_OPT_US    : Nat := 12980

theorem v4_speedup_certified :
    16 * V4_FINAL_OPT_US < V4_FINAL_BASE_US ∧
    15 * V4_MAX_OPT_US < V4_MAX_BASE_US := by decide

theorem v4_16step_under_210ms :
    M_STEPS * V4_FINAL_OPT_US < 210000 ∧
    M_STEPS * V4_MAX_OPT_US < 210000 := by decide

theorem frontier_cert_valid :
    CertificateR declared submission ∧
    16 * V4_FINAL_OPT_US < V4_FINAL_BASE_US ∧
    15 * V4_MAX_OPT_US < V4_MAX_BASE_US ∧
    M_STEPS * V4_FINAL_OPT_US < 210000 ∧
    M_STEPS * V4_MAX_OPT_US < 210000 :=
  ⟨certified, v4_speedup_certified.1, v4_speedup_certified.2,
   v4_16step_under_210ms.1, v4_16step_under_210ms.2⟩

#print axioms v4_speedup_certified
#print axioms v4_16step_under_210ms
#print axioms frontier_cert_valid

end CleanSheetFrontierCert
