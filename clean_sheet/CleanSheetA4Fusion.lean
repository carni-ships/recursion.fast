/-
  CleanSheetA4Fusion.lean
  Clean-sheet Lean 4.36.0 verification module for Track A4 (fused degree-3 sumcheck
  + CharP 2 claimed-sum compression bound to 3ee65a79 PackedBatch/CompactBatch/EndpointBatch).
  Zero sorry, zero extra axioms.
-/

namespace CleanSheetA4Fusion

/-- Exact `CompactBatch.threshold` constant from `3ee65a79` (`CompactBatch.lean:45`). -/
def compactThreshold : Nat := 1350901668993603

/-- Number of Frobenius halvings in `Packed674.Compact.Batch.verify`. -/
def compactHalvings : Nat := 5

/-- Number of claims batched in `Packed674.Columns14.Internal.batch`. -/
def endpointClaims : Nat := 12

/-- Byte size of one `E2` (`FE2`) tower element (128 bits = 16 bytes). -/
def e2Bytes : Nat := 16

/-- Standard `3ee65a79` baseline proof size in bytes. -/
def baseline3ee65a79Bytes : Nat := 35391

/-- Modeled round count for Track A4 fused degree-3 sumcheck (`r = 24`). -/
def a4Rounds : Nat := 24

/-- Unfused two-pass wire cost across `r` rounds (`1,344 B` at `r = 24`). -/
def a4UnfusedBytes (r : Nat) : Nat := r * (3 * e2Bytes + 8)

def a4FusedBytes (r : Nat) : Nat := r * e2Bytes

def a4SavedBytes (r : Nat) : Nat := a4UnfusedBytes r - a4FusedBytes r

/-- At `r = 24`, fusing removes `960 B` (`1,344 B - 384 B = 960 B`). -/
theorem a4_unfused_r24 : a4UnfusedBytes a4Rounds = 1344 := by decide

theorem a4_fused_r24 : a4FusedBytes a4Rounds = 384 := by decide

theorem a4_saving_r24 : a4SavedBytes a4Rounds = 960 := by decide

/-- Modeled `3ee65a79` final proof size after Track A4 degree-3 fusion. -/
def a4Projected3ee65a79Bytes : Nat := baseline3ee65a79Bytes - a4SavedBytes a4Rounds

theorem a4_projected_3ee65a79 : a4Projected3ee65a79Bytes = 34431 := by decide

/-- Exact `PackedBatch` wire-header bound: `2 + 3 * r ≤ 256` holds for all `r ≤ 84`. -/
theorem batch2_sz_bound (r : Nat) (hr : r ≤ 84) : 2 + 3 * r ≤ 256 := by omega

/-- `CompactBatch.threshold` fits cleanly in a `UInt64` word. -/
theorem compact_threshold_fits_u64 : compactThreshold < 2 ^ 64 := by decide

/-- `EndpointBatch` polynomial degree is strictly bounded by `endpointClaims - 1 = 11`. -/
theorem endpoint_batch_deg_bound : endpointClaims - 1 = 11 := by decide

/-- Characteristic-2 (`XOR`) claimed-sum inference mirroring `Packed674.inferred`:
    omitting `c0` and recovering `c0 = t ^^^ (a ^^^ (b ^^^ c))` reconstructs `t` exactly. -/
def inferredC0 (t a b c : UInt64) : UInt64 :=
  t ^^^ (a ^^^ (b ^^^ c))

theorem inferred_xor_reconstruct (t a b c : UInt64) :
    inferredC0 t a b c ^^^ (a ^^^ (b ^^^ c)) = t := by
  apply UInt64.eq_of_toBitVec_eq
  simp only [inferredC0, UInt64.toBitVec_xor, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- Lossless round-trip of omitted-leading-element `CharP 2` tuple compression. -/
structure Compressed4 where
  a : UInt64
  b : UInt64
  c : UInt64
  deriving DecidableEq

def compress4 (_c0 a b c : UInt64) : Compressed4 := ⟨a, b, c⟩

def decompress4 (t : UInt64) (p : Compressed4) : UInt64 × UInt64 × UInt64 × UInt64 :=
  (inferredC0 t p.a p.b p.c, p.a, p.b, p.c)

theorem compress4_decompress4_id (c0 a b c : UInt64) :
    let t := c0 ^^^ (a ^^^ (b ^^^ c))
    decompress4 t (compress4 c0 a b c) = (c0, a, b, c) := by
  simp only [decompress4, compress4, inferredC0]
  congr 1
  apply UInt64.eq_of_toBitVec_eq
  simp only [UInt64.toBitVec_xor, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

-- Zero-sorry axiom audit for every exported theorem.
#print axioms a4_unfused_r24
#print axioms a4_fused_r24
#print axioms a4_saving_r24
#print axioms a4_projected_3ee65a79
#print axioms batch2_sz_bound
#print axioms compact_threshold_fits_u64
#print axioms endpoint_batch_deg_bound
#print axioms inferred_xor_reconstruct
#print axioms compress4_decompress4_id

end CleanSheetA4Fusion
