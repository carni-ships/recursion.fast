import CleanSheetCore
import CleanSheetSoundness
import CleanSheetExtractor
import CleanSheetA2Emit
import RunnerBridge

namespace CleanSheetVM

open CleanSheetCore CleanSheetSoundness CleanSheetA2Emit CleanSheetExtractor RunnerBridge

structure VMCost where
  keccakAbsorbFuel : Nat
  sumcheckRndFuel  : Nat
  pathTagBitFuel   : Nat
  a1MaskFuel       : Nat
  inplace62Fuel    : Nat
  deriving Repr

def defaultVMCost : VMCost :=
  { keccakAbsorbFuel := 2400
    sumcheckRndFuel  := 320
    pathTagBitFuel   := 12
    a1MaskFuel       := 48
    inplace62Fuel    := 640 }

def stepFuel (c : VMCost) (keccakCalls rounds tagBits sibs : Nat) : Nat :=
  keccakCalls * c.keccakAbsorbFuel +
  rounds * c.sumcheckRndFuel +
  tagBits * c.pathTagBitFuel +
  sibs * c.a1MaskFuel +
  c.inplace62Fuel

def words32 : Nat := (95077 + 7) / 8

def fuelAllowance (words : Nat) : Nat :=
  FUEL_BASE + 8192 * words

def cs02_32_stepFuel : Nat :=
  stepFuel defaultVMCost 750 24 1800 646

def cs02_48_stepFuel : Nat :=
  stepFuel defaultVMCost 920 24 2100 720

theorem cs02_32_vm_fuel_safe :
    M_STEPS * cs02_32_stepFuel + cs02Cert32.fuelUsed < fuelAllowance words32 := by
  decide

theorem cs02_48_vm_fuel_safe :
    M_STEPS * cs02_48_stepFuel + cs02Cert48.fuelUsed < fuelAllowance words32 := by
  decide

theorem cs02_32_time_well_under_cap :
    cs02_32_stepFuel < 2 * 3000000 ∧ 2 < V_CAP_MS := by
  decide

theorem cs02_32_full_vm_cert :
    cs02Cert32.completeness0 = true ∧
    totalNum cs02Cert32.ledger ≤ 16 ∧
    FULL_BAD_COUNT * TARGET_DENOM ≤ LOG_SPACE ∧
    M_STEPS * cs02_32_stepFuel + cs02Cert32.fuelUsed < fuelAllowance words32 ∧
    cs02_32_stepFuel < 2 * 3000000 ∧
    wr902eBytes - 131 * omittedBytes cs02Cert32.dropZ = 95077 := by
  refine ⟨rfl, cleanLedger_sound_128, fullBadCount_strictly_sound_128,
          cs02_32_vm_fuel_safe, cs02_32_time_well_under_cap.1, by decide⟩

#print axioms cs02_32_vm_fuel_safe
#print axioms cs02_48_vm_fuel_safe
#print axioms cs02_32_time_well_under_cap
#print axioms cs02_32_full_vm_cert

end CleanSheetVM
