/-
  Kernel-verified soundness-exponent inequalities for Idea #1 (Beyond-Johnson MCA)
  at R = [7, 10, 15], grinds = [24, 24, 19], target = 128 bits per query:
    - Required exponent: q * (alpha_bits) >= 128 - grind_bits
    - MCA (R * 0.75): alpha_bits = (3 * R) / 4 (in quarter-bits: 3*R)
        L0: 20 * 21 = 420 >= 4 * (128 - 24) = 416
        L1: 14 * 30 = 420 >= 4 * (128 - 24) = 416
        L2: 10 * 45 = 450 >= 4 * (128 - 19) = 436
    - Capacity (R * 1.0): alpha_bits = R
        L0: 15 * 7  = 105 >= 128 - 24 = 104
        L1: 11 * 10 = 110 >= 128 - 24 = 104
        L2:  8 * 15 = 120 >= 128 - 19 = 109
-/

namespace CleanSheet.BeyondJohnson

theorem mca075_L0 : 20 * (3 * 7)  ≥ 4 * (128 - 24) := by decide
theorem mca075_L1 : 14 * (3 * 10) ≥ 4 * (128 - 24) := by decide
theorem mca075_L2 : 10 * (3 * 15) ≥ 4 * (128 - 19) := by decide
theorem mca075_total_q : 20 + 14 + 10 = 44 := by decide

theorem cap100_L0 : 15 * 7  ≥ 128 - 24 := by decide
theorem cap100_L1 : 11 * 10 ≥ 128 - 24 := by decide
theorem cap100_L2 :  8 * 15 ≥ 128 - 19 := by decide
theorem cap100_total_q : 15 + 11 + 8 = 34 := by decide

end CleanSheet.BeyondJohnson
