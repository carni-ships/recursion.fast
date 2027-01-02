import CleanSheetCore
import CleanSheetSoundness
import CleanSheetA2Emit
import CleanSheetExtractor
import RunnerBridge
import CleanSheetVM
import CleanSheet131kCert

namespace CleanSheetSolutionStub

open CleanSheetCore CleanSheetSoundness CleanSheetA2Emit CleanSheetExtractor
open RunnerBridge CleanSheetVM CleanSheet131kCert

structure Declared where
  εNum : Nat
  εDen : Nat
  δNum : Nat
  δDen : Nat
  qV   : Nat
  fuel : Nat → Nat

def declared : Declared where
  εNum := 1
  εDen := 340282366920938463463374607431768211456
  δNum := 0
  δDen := 1
  qV   := 16384
  fuel t := 281474976710656 + 8192 * t

structure SubmissionPkg where
  magic       : String
  bridgeCert  : RunnerBridgeCert
  stepFuel    : Nat
  sitesPerRun : Nat
  proofBytes  : Nat
  deriving Repr

def CertificateR (d : Declared) (s : SubmissionPkg) : Prop :=
  d.εNum * 2 ^ 128 = d.εDen ∧
  d.δNum = 0 ∧
  d.qV = Q_CAP ∧
  s.bridgeCert.completeness0 = true ∧
  totalNum s.bridgeCert.ledger ≤ 16 ∧
  FULL_BAD_COUNT * TARGET_DENOM ≤ LOG_SPACE ∧
  M_STEPS * s.bridgeCert.queriesPerRun ≤ d.qV ∧
  M_STEPS * s.stepFuel + s.bridgeCert.fuelUsed < d.fuel ((s.proofBytes + 7) / 8) ∧
  M_STEPS * s.sitesPerRun = SUM_N

def submission : SubmissionPkg :=
  { magic       := "CS02"
    bridgeCert  := cs02Cert32
    stepFuel    := cs02_32_stepFuel
    sitesPerRun := SITES_PER_STEP
    proofBytes  := 95077 }

theorem declared_eq :
    declared.εDen = TARGET_DENOM ∧
    declared.δNum = 0 ∧
    declared.qV = Q_CAP ∧
    declared.fuel words32 = fuelAllowance words32 := by
  decide

theorem certified : CertificateR declared submission := by
  refine ⟨by decide, rfl, rfl, rfl, cleanLedger_sound_128,
          fullBadCount_strictly_sound_128, by decide,
          cs02_32_vm_fuel_safe, phase3c_domain_exact⟩

#print axioms declared_eq
#print axioms certified

end CleanSheetSolutionStub
