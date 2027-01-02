set_option autoImplicit false

namespace Mchg1Bit

def mchgWidthCode (t : Nat) : Nat := 256 - t
def mchgBitsOfCode (c : Nat) : Nat := 256 - c

theorem mchgBitsOfCode_widthCode {t : Nat} (hlo : 225 ≤ t) (hhi : t ≤ 256) :
    mchgBitsOfCode (mchgWidthCode t) = t := by
  unfold mchgBitsOfCode mchgWidthCode; omega

theorem mchgWidthCode_lt_32 {t : Nat} (hlo : 225 ≤ t) (hhi : t ≤ 256) :
    mchgWidthCode t < 32 := by
  unfold mchgWidthCode; omega

def hdr5InternalTag (t : Nat) : Nat := 0xE0 + mchgWidthCode t
def hdr5LeafTag (t : Nat) : Nat := 0xC0 + mchgWidthCode t

theorem tag_ranges_disjoint {t1 t2 : Nat}
    (h1l : 225 ≤ t1) (h1h : t1 ≤ 256) (h2l : 225 ≤ t2) (h2h : t2 ≤ 256) :
    0xC0 ≤ hdr5LeafTag t1 ∧ hdr5LeafTag t1 ≤ 0xDF ∧
    0xE0 ≤ hdr5InternalTag t2 ∧ hdr5InternalTag t2 ≤ 0xFF ∧
    hdr5LeafTag t1 ≠ hdr5InternalTag t2 := by
  unfold hdr5LeafTag hdr5InternalTag mchgWidthCode; omega

def mchgBitsList : List (List Nat) :=
  [[248, 248, 248, 248, 248, 248, 242, 240, 238, 237, 236, 235, 234, 233, 232, 231, 230, 229, 228, 228, 228, 226, 225],
   [248, 248, 248, 248, 248, 248, 245, 242, 240, 238, 237, 236, 235, 234, 233, 232, 231, 230, 229, 228, 227, 226],
   [248, 248, 248, 248, 248, 248, 248, 247, 243, 241, 239, 238, 237, 236, 235, 234, 233, 232, 231, 230, 229, 228]]

def mchgWidthOK (b : Nat) : Bool := decide (225 ≤ b ∧ b ≤ 256)

def scheduleShapeOK : Bool :=
  mchgBitsList.length == 3 &&
  (mchgBitsList.getD 0 []).length == 23 &&
  (mchgBitsList.getD 1 []).length == 22 &&
  (mchgBitsList.getD 2 []).length == 22 &&
  mchgBitsList.all (fun row => row.all mchgWidthOK && row.headD 0 == 248)

theorem scheduleShapeOK_eq_true : scheduleShapeOK = true := by decide

def mchgTruncCount : Nat :=
  (mchgBitsList.map fun row => (row.filter fun b => decide (b < 248)).length).sum

theorem mchgTruncCount_eq : mchgTruncCount = 48 ∧ mchgTruncCount ≤ 64 := by decide

end Mchg1Bit
