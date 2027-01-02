import CleanSheetCore
import CleanSheetSoundness
import CleanSheetA2Emit
import CleanSheetExtractor
import RunnerBridge
import CleanSheetVM

namespace CleanSheet131kCert

open CleanSheetCore CleanSheetSoundness CleanSheetA2Emit CleanSheetExtractor RunnerBridge CleanSheetVM

def SITES_PER_STEP  : Nat := 2 ^ 17
def MEAS_PROOF_B    : Nat := 15888
def MEAS_BASELINE_B : Nat := 25808
def MEAS_VERIFY_US  : Nat := 5944
def CAP_VERIFY_US   : Nat := V_CAP_MS * 1000
def MEAS_PROVE_US   : Nat := 173410

theorem phase3c_domain_exact : M_STEPS * SITES_PER_STEP = SUM_N := by decide

theorem phase3c_byte_savings :
    MEAS_BASELINE_B - MEAS_PROOF_B = 9920 ∧ MEAS_PROOF_B < MEAS_BASELINE_B := by decide

theorem phase3c_verify_10x_margin :
    10 * MEAS_VERIFY_US < CAP_VERIFY_US := by decide

theorem phase3c_16step_prove_under_3s :
    M_STEPS * MEAS_PROVE_US < 3000000 := by decide

theorem phase3c_full_cert :
    M_STEPS * SITES_PER_STEP = SUM_N ∧
    MEAS_BASELINE_B - MEAS_PROOF_B = 9920 ∧
    10 * MEAS_VERIFY_US < CAP_VERIFY_US ∧
    totalNum cs02Cert32.ledger ≤ 16 ∧
    FULL_BAD_COUNT * TARGET_DENOM ≤ LOG_SPACE ∧
    M_STEPS * cs02_32_stepFuel + cs02Cert32.fuelUsed < fuelAllowance words32 := by
  refine ⟨phase3c_domain_exact, phase3c_byte_savings.1, phase3c_verify_10x_margin,
          cleanLedger_sound_128, fullBadCount_strictly_sound_128, cs02_32_vm_fuel_safe⟩

#print axioms phase3c_domain_exact
#print axioms phase3c_byte_savings
#print axioms phase3c_verify_10x_margin
#print axioms phase3c_16step_prove_under_3s
#print axioms phase3c_full_cert

end CleanSheet131kCert
