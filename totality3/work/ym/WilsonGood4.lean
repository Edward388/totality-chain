/-
  ym/WilsonGood4 — T45, G70 for β ≤ 8, 16, 64: the normalised truncated SU(2) Wilson weight wl(t, 28, L) is v-good for
  every 0 < t with t² ≤ 16 (β = 2t ≤ 8) and every length L ≥ 65. The tail condition of WilsonGoodT.wl_good_big at
  K' = 27 (truncation 29) is discharged by WilsonTailN.tail_ok with the two numeric checks
  8·16 ≤ 29² and 2·2^{58}·16^{29} ≤ (28!)². Lean 4 core only, no axioms.
-/
import ym.WilsonGoodT

namespace WilsonGood4

open YMChain LinkIntegral SU2Char QBinom HeatPair SU2CharExp

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

theorem num1 : 8 * 16 ≤ (27 + 2) * (27 + 2) := by decide

theorem num2 : 2 * (2 ^ ((27 + 2) + (27 + 2)) * 16 ^ (27 + 2)) ≤ fact (27 + 1) * fact (27 + 1) := by decide

/-- **the truncated Wilson weight is v-good for β ≤ 8** (truncation 29, length L ≥ 65) -/
theorem wl_good8 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (htne : t ≠ K.zero)
    (ht : O.le (K.mul t t) (cN K 16)) (L : Nat) (hL : 65 ≤ L) :
    L1Full.Good K O (WilsonCone.wl K O F t 28 L) := by
  have tail := WilsonTailN.tail_ok K O F h1 h10 16 27 (27 + 3) (K.mul t t) (O.mul_nonneg _ _ ht0 ht0) ht num1 num2
  exact WilsonGoodT.wl_good_big K O F h1 h10 t ht0 htne 16 27 L ht tail
    (Nat.le_trans (by decide) hL) (Nat.le_trans (by decide) (Nat.le_succ_of_le hL)) hL

theorem num3 : 8 * 64 ≤ (78 + 2) * (78 + 2) := by decide

theorem num4 : 2 * (2 ^ ((78 + 2) + (78 + 2)) * 64 ^ (78 + 2)) ≤ fact (78 + 1) * fact (78 + 1) := by decide

/-- **the truncated Wilson weight is v-good for β ≤ 16** (truncation 80, length L ≥ 257) -/
theorem wl_good16 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (htne : t ≠ K.zero)
    (ht : O.le (K.mul t t) (cN K 64)) (L : Nat) (hL : 257 ≤ L) :
    L1Full.Good K O (WilsonCone.wl K O F t 79 L) := by
  have tail := WilsonTailN.tail_ok K O F h1 h10 64 78 (78 + 3) (K.mul t t) (O.mul_nonneg _ _ ht0 ht0) ht num3 num4
  exact WilsonGoodT.wl_good_big K O F h1 h10 t ht0 htne 64 78 L ht tail
    (Nat.le_trans (by decide) hL) (Nat.le_trans (by decide) (Nat.le_succ_of_le hL)) hL

theorem num5 : 8 * 1024 ≤ (318 + 2) * (318 + 2) := by decide

set_option maxRecDepth 100000 in
theorem num6 : 2 * (2 ^ ((318 + 2) + (318 + 2)) * 1024 ^ (318 + 2)) ≤ fact (318 + 1) * fact (318 + 1) := by decide

/-- **the truncated Wilson weight is v-good for β ≤ 64** (truncation 320, length L ≥ 4097) -/
theorem wl_good64 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (htne : t ≠ K.zero)
    (ht : O.le (K.mul t t) (cN K 1024)) (L : Nat) (hL : 4097 ≤ L) :
    L1Full.Good K O (WilsonCone.wl K O F t 319 L) := by
  have tail := WilsonTailN.tail_ok K O F h1 h10 1024 318 (318 + 3) (K.mul t t) (O.mul_nonneg _ _ ht0 ht0) ht num5 num6
  exact WilsonGoodT.wl_good_big K O F h1 h10 t ht0 htne 1024 318 L ht tail
    (Nat.le_trans (by decide) hL) (Nat.le_trans (by decide) (Nat.le_succ_of_le hL)) hL

end WilsonGood4

#print axioms WilsonGood4.num1
#print axioms WilsonGood4.num2
#print axioms WilsonGood4.wl_good8
#print axioms WilsonGood4.wl_good16
#print axioms WilsonGood4.wl_good64
#print axioms WilsonGood4.num3
#print axioms WilsonGood4.num4
#print axioms WilsonGood4.num5
#print axioms WilsonGood4.num6
