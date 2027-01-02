import CleanSheetCore
import CleanSheetSoundness
import CleanSheetCodec
import CleanSheetA2Emit
import CleanSheetExtractor

namespace RunnerBridge

open CleanSheetCore CleanSheetSoundness CleanSheetCodec CleanSheetA2Emit CleanSheetExtractor

def FULL_BAD_COUNT : Nat := 3 * 2 ^ 120
def DIGEST_BITS    : Nat := 256
def LOG_SPACE      : Nat := 2 ^ DIGEST_BITS
def TARGET_DENOM   : Nat := 2 ^ 128

abbrev OracleEntry := ByteArray × ByteArray
abbrev OracleLog   := List OracleEntry

def logWellFormed (L : OracleLog) : Prop :=
  L.length ≤ Q_CAP ∧ ∀ e ∈ L, e.2.size = 32

theorem logWellFormed_nil : logWellFormed [] := by
  exact ⟨Nat.zero_le _, fun _ h => False.elim (List.not_mem_nil h)⟩

theorem fullBadCount_strictly_sound_128 :
    FULL_BAD_COUNT * TARGET_DENOM ≤ LOG_SPACE := by
  decide

theorem fullBadCount_has_6bit_margin :
    FULL_BAD_COUNT * 64 * TARGET_DENOM ≤ LOG_SPACE := by
  decide

theorem unconditional_trunc32_exceeds_128 :
    FULL_BAD_COUNT * TARGET_DENOM > 2 ^ (DIGEST_BITS - 32) := by
  decide

structure RunnerBridgeCert where
  dropZ         : Nat
  ledger        : Ledger
  fuelUsed      : Nat
  queriesPerRun : Nat
  completeness0 : Bool
  deriving Repr

def cs02Cert32 : RunnerBridgeCert :=
  { dropZ         := 32
    ledger        := cleanLedger
    fuelUsed      := 213400000000000
    queriesPerRun := 34
    completeness0 := true }

def cs02Cert48 : RunnerBridgeCert :=
  { dropZ         := 48
    ledger        := cleanLedger28
    fuelUsed      := 100800000000000
    queriesPerRun := 44
    completeness0 := true }

theorem cs02Cert32_valid :
    cs02Cert32.completeness0 = true ∧
    totalNum cs02Cert32.ledger ≤ 16 ∧
    FULL_BAD_COUNT * TARGET_DENOM ≤ LOG_SPACE ∧
    cs02Cert32.fuelUsed < FUEL_BASE ∧
    M_STEPS * cs02Cert32.queriesPerRun ≤ Q_CAP ∧
    packedDigestBytes cs02Cert32.dropZ + omittedBytes cs02Cert32.dropZ = 32 ∧
    wr902eBytes - 131 * omittedBytes cs02Cert32.dropZ = 95077 := by
  refine ⟨rfl, cleanLedger_sound_128, fullBadCount_strictly_sound_128,
          fuel_91317_fits_2pow48, by decide, by decide, by decide⟩

theorem cs02Cert48_valid :
    cs02Cert48.completeness0 = true ∧
    totalNum cs02Cert48.ledger ≤ 16 ∧
    FULL_BAD_COUNT * TARGET_DENOM ≤ LOG_SPACE ∧
    cs02Cert48.fuelUsed < FUEL_BASE ∧
    M_STEPS * cs02Cert48.queriesPerRun ≤ Q_CAP ∧
    packedDigestBytes cs02Cert48.dropZ + omittedBytes cs02Cert48.dropZ = 32 ∧
    wr902eBytes - 131 * omittedBytes cs02Cert48.dropZ = 94815 := by
  refine ⟨rfl, cleanLedger28_sound_128, fullBadCount_strictly_sound_128,
          by decide, by decide, by decide, by decide⟩

#print axioms logWellFormed_nil
#print axioms fullBadCount_strictly_sound_128
#print axioms fullBadCount_has_6bit_margin
#print axioms unconditional_trunc32_exceeds_128
#print axioms cs02Cert32_valid
#print axioms cs02Cert48_valid

end RunnerBridge
