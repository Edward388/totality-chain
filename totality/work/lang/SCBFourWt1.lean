/-
  lang/SCBFourWt1 — SC_MAP step S11-B6, Fourier route (g = 1): the Fourier correspondence F of lang/SCBFourExp1
  anticommutes with the weight operator H = deg − g of the sl_2 triple (lang/SCBExtWt), which on the digits
  0, 1, 2, 3 (1, x, y, x ∧ y) is diag(−1, 0, 0, 1): with matrices acting by e_a ↦ Σ_c M_(a c) e_c,
      (F ∘ H)_(a c) = −(H ∘ F)_(a c)                                                               (fh_ac, 16 entries)
  since F sends degree k to degree 2 − k. With lang/SCBFourMukai1 (F L = −Λ F, F Λ = −L F) this says that F acts
  on the sl_2 triple (L, H, Λ) as the Weyl element (L, H, Λ) ↦ (−Λ, −H, −L) for g = 1. It does not close B6.
    fh_00, fh_01, fh_02, fh_03, fh_10, fh_11, fh_12, fh_13, fh_20, fh_21, fh_22, fh_23, fh_30, fh_31, fh_32, fh_33
  Lean 4 core plus lang/SCBFourExp1; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBFourExp1

namespace SCBFourWt1

open DetChain LibRing SCBExtMul SCBFourExp1

section
variable {R : Type} (K : CRing R)

theorem fh_00 : K.add (K.add (K.add (K.mul (K.neg K.one) (corr K (expT K) 0 0)) (K.mul K.zero (corr K (expT K) 1 0))) (K.mul K.zero (corr K (expT K) 2 0))) (K.mul K.zero (corr K (expT K) 3 0))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 0 0) (K.neg K.one)) (K.mul (corr K (expT K) 0 1) K.zero)) (K.mul (corr K (expT K) 0 2) K.zero)) (K.mul (corr K (expT K) 0 3) K.zero)) := by
  rw [SCBFourExp1.four_00 K, SCBFourExp1.four_10 K, SCBFourExp1.four_01 K, SCBFourExp1.four_20 K, SCBFourExp1.four_02 K, SCBFourExp1.four_30 K, SCBFourExp1.four_03 K]
  lib_ring

theorem fh_01 : K.add (K.add (K.add (K.mul (K.neg K.one) (corr K (expT K) 0 1)) (K.mul K.zero (corr K (expT K) 1 1))) (K.mul K.zero (corr K (expT K) 2 1))) (K.mul K.zero (corr K (expT K) 3 1))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 0 0) K.zero) (K.mul (corr K (expT K) 0 1) K.zero)) (K.mul (corr K (expT K) 0 2) K.zero)) (K.mul (corr K (expT K) 0 3) K.zero)) := by
  rw [SCBFourExp1.four_01 K, SCBFourExp1.four_00 K, SCBFourExp1.four_11 K, SCBFourExp1.four_21 K, SCBFourExp1.four_02 K, SCBFourExp1.four_31 K, SCBFourExp1.four_03 K]
  lib_ring

theorem fh_02 : K.add (K.add (K.add (K.mul (K.neg K.one) (corr K (expT K) 0 2)) (K.mul K.zero (corr K (expT K) 1 2))) (K.mul K.zero (corr K (expT K) 2 2))) (K.mul K.zero (corr K (expT K) 3 2))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 0 0) K.zero) (K.mul (corr K (expT K) 0 1) K.zero)) (K.mul (corr K (expT K) 0 2) K.zero)) (K.mul (corr K (expT K) 0 3) K.zero)) := by
  rw [SCBFourExp1.four_02 K, SCBFourExp1.four_00 K, SCBFourExp1.four_12 K, SCBFourExp1.four_01 K, SCBFourExp1.four_22 K, SCBFourExp1.four_32 K, SCBFourExp1.four_03 K]
  lib_ring

theorem fh_03 : K.add (K.add (K.add (K.mul (K.neg K.one) (corr K (expT K) 0 3)) (K.mul K.zero (corr K (expT K) 1 3))) (K.mul K.zero (corr K (expT K) 2 3))) (K.mul K.zero (corr K (expT K) 3 3))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 0 0) K.zero) (K.mul (corr K (expT K) 0 1) K.zero)) (K.mul (corr K (expT K) 0 2) K.zero)) (K.mul (corr K (expT K) 0 3) K.one)) := by
  rw [SCBFourExp1.four_03 K, SCBFourExp1.four_00 K, SCBFourExp1.four_13 K, SCBFourExp1.four_01 K, SCBFourExp1.four_23 K, SCBFourExp1.four_02 K, SCBFourExp1.four_33 K]
  lib_ring

theorem fh_10 : K.add (K.add (K.add (K.mul K.zero (corr K (expT K) 0 0)) (K.mul K.zero (corr K (expT K) 1 0))) (K.mul K.zero (corr K (expT K) 2 0))) (K.mul K.zero (corr K (expT K) 3 0))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 1 0) (K.neg K.one)) (K.mul (corr K (expT K) 1 1) K.zero)) (K.mul (corr K (expT K) 1 2) K.zero)) (K.mul (corr K (expT K) 1 3) K.zero)) := by
  rw [SCBFourExp1.four_00 K, SCBFourExp1.four_10 K, SCBFourExp1.four_11 K, SCBFourExp1.four_20 K, SCBFourExp1.four_12 K, SCBFourExp1.four_30 K, SCBFourExp1.four_13 K]
  lib_ring

theorem fh_11 : K.add (K.add (K.add (K.mul K.zero (corr K (expT K) 0 1)) (K.mul K.zero (corr K (expT K) 1 1))) (K.mul K.zero (corr K (expT K) 2 1))) (K.mul K.zero (corr K (expT K) 3 1))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 1 0) K.zero) (K.mul (corr K (expT K) 1 1) K.zero)) (K.mul (corr K (expT K) 1 2) K.zero)) (K.mul (corr K (expT K) 1 3) K.zero)) := by
  rw [SCBFourExp1.four_01 K, SCBFourExp1.four_10 K, SCBFourExp1.four_11 K, SCBFourExp1.four_21 K, SCBFourExp1.four_12 K, SCBFourExp1.four_31 K, SCBFourExp1.four_13 K]
  lib_ring

theorem fh_12 : K.add (K.add (K.add (K.mul K.zero (corr K (expT K) 0 2)) (K.mul K.zero (corr K (expT K) 1 2))) (K.mul K.zero (corr K (expT K) 2 2))) (K.mul K.zero (corr K (expT K) 3 2))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 1 0) K.zero) (K.mul (corr K (expT K) 1 1) K.zero)) (K.mul (corr K (expT K) 1 2) K.zero)) (K.mul (corr K (expT K) 1 3) K.zero)) := by
  rw [SCBFourExp1.four_02 K, SCBFourExp1.four_10 K, SCBFourExp1.four_12 K, SCBFourExp1.four_11 K, SCBFourExp1.four_22 K, SCBFourExp1.four_32 K, SCBFourExp1.four_13 K]
  lib_ring

theorem fh_13 : K.add (K.add (K.add (K.mul K.zero (corr K (expT K) 0 3)) (K.mul K.zero (corr K (expT K) 1 3))) (K.mul K.zero (corr K (expT K) 2 3))) (K.mul K.zero (corr K (expT K) 3 3))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 1 0) K.zero) (K.mul (corr K (expT K) 1 1) K.zero)) (K.mul (corr K (expT K) 1 2) K.zero)) (K.mul (corr K (expT K) 1 3) K.one)) := by
  rw [SCBFourExp1.four_03 K, SCBFourExp1.four_10 K, SCBFourExp1.four_13 K, SCBFourExp1.four_11 K, SCBFourExp1.four_23 K, SCBFourExp1.four_12 K, SCBFourExp1.four_33 K]
  lib_ring

theorem fh_20 : K.add (K.add (K.add (K.mul K.zero (corr K (expT K) 0 0)) (K.mul K.zero (corr K (expT K) 1 0))) (K.mul K.zero (corr K (expT K) 2 0))) (K.mul K.zero (corr K (expT K) 3 0))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 2 0) (K.neg K.one)) (K.mul (corr K (expT K) 2 1) K.zero)) (K.mul (corr K (expT K) 2 2) K.zero)) (K.mul (corr K (expT K) 2 3) K.zero)) := by
  rw [SCBFourExp1.four_00 K, SCBFourExp1.four_20 K, SCBFourExp1.four_10 K, SCBFourExp1.four_21 K, SCBFourExp1.four_22 K, SCBFourExp1.four_30 K, SCBFourExp1.four_23 K]
  lib_ring

theorem fh_21 : K.add (K.add (K.add (K.mul K.zero (corr K (expT K) 0 1)) (K.mul K.zero (corr K (expT K) 1 1))) (K.mul K.zero (corr K (expT K) 2 1))) (K.mul K.zero (corr K (expT K) 3 1))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 2 0) K.zero) (K.mul (corr K (expT K) 2 1) K.zero)) (K.mul (corr K (expT K) 2 2) K.zero)) (K.mul (corr K (expT K) 2 3) K.zero)) := by
  rw [SCBFourExp1.four_01 K, SCBFourExp1.four_20 K, SCBFourExp1.four_11 K, SCBFourExp1.four_21 K, SCBFourExp1.four_22 K, SCBFourExp1.four_31 K, SCBFourExp1.four_23 K]
  lib_ring

theorem fh_22 : K.add (K.add (K.add (K.mul K.zero (corr K (expT K) 0 2)) (K.mul K.zero (corr K (expT K) 1 2))) (K.mul K.zero (corr K (expT K) 2 2))) (K.mul K.zero (corr K (expT K) 3 2))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 2 0) K.zero) (K.mul (corr K (expT K) 2 1) K.zero)) (K.mul (corr K (expT K) 2 2) K.zero)) (K.mul (corr K (expT K) 2 3) K.zero)) := by
  rw [SCBFourExp1.four_02 K, SCBFourExp1.four_20 K, SCBFourExp1.four_12 K, SCBFourExp1.four_21 K, SCBFourExp1.four_22 K, SCBFourExp1.four_32 K, SCBFourExp1.four_23 K]
  lib_ring

theorem fh_23 : K.add (K.add (K.add (K.mul K.zero (corr K (expT K) 0 3)) (K.mul K.zero (corr K (expT K) 1 3))) (K.mul K.zero (corr K (expT K) 2 3))) (K.mul K.zero (corr K (expT K) 3 3))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 2 0) K.zero) (K.mul (corr K (expT K) 2 1) K.zero)) (K.mul (corr K (expT K) 2 2) K.zero)) (K.mul (corr K (expT K) 2 3) K.one)) := by
  rw [SCBFourExp1.four_03 K, SCBFourExp1.four_20 K, SCBFourExp1.four_13 K, SCBFourExp1.four_21 K, SCBFourExp1.four_23 K, SCBFourExp1.four_22 K, SCBFourExp1.four_33 K]
  lib_ring

theorem fh_30 : K.add (K.add (K.add (K.mul K.zero (corr K (expT K) 0 0)) (K.mul K.zero (corr K (expT K) 1 0))) (K.mul K.zero (corr K (expT K) 2 0))) (K.mul K.one (corr K (expT K) 3 0))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 3 0) (K.neg K.one)) (K.mul (corr K (expT K) 3 1) K.zero)) (K.mul (corr K (expT K) 3 2) K.zero)) (K.mul (corr K (expT K) 3 3) K.zero)) := by
  rw [SCBFourExp1.four_00 K, SCBFourExp1.four_30 K, SCBFourExp1.four_10 K, SCBFourExp1.four_31 K, SCBFourExp1.four_20 K, SCBFourExp1.four_32 K, SCBFourExp1.four_33 K]
  lib_ring

theorem fh_31 : K.add (K.add (K.add (K.mul K.zero (corr K (expT K) 0 1)) (K.mul K.zero (corr K (expT K) 1 1))) (K.mul K.zero (corr K (expT K) 2 1))) (K.mul K.one (corr K (expT K) 3 1))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 3 0) K.zero) (K.mul (corr K (expT K) 3 1) K.zero)) (K.mul (corr K (expT K) 3 2) K.zero)) (K.mul (corr K (expT K) 3 3) K.zero)) := by
  rw [SCBFourExp1.four_01 K, SCBFourExp1.four_30 K, SCBFourExp1.four_11 K, SCBFourExp1.four_31 K, SCBFourExp1.four_21 K, SCBFourExp1.four_32 K, SCBFourExp1.four_33 K]
  lib_ring

theorem fh_32 : K.add (K.add (K.add (K.mul K.zero (corr K (expT K) 0 2)) (K.mul K.zero (corr K (expT K) 1 2))) (K.mul K.zero (corr K (expT K) 2 2))) (K.mul K.one (corr K (expT K) 3 2))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 3 0) K.zero) (K.mul (corr K (expT K) 3 1) K.zero)) (K.mul (corr K (expT K) 3 2) K.zero)) (K.mul (corr K (expT K) 3 3) K.zero)) := by
  rw [SCBFourExp1.four_02 K, SCBFourExp1.four_30 K, SCBFourExp1.four_12 K, SCBFourExp1.four_31 K, SCBFourExp1.four_22 K, SCBFourExp1.four_32 K, SCBFourExp1.four_33 K]
  lib_ring

theorem fh_33 : K.add (K.add (K.add (K.mul K.zero (corr K (expT K) 0 3)) (K.mul K.zero (corr K (expT K) 1 3))) (K.mul K.zero (corr K (expT K) 2 3))) (K.mul K.one (corr K (expT K) 3 3))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 3 0) K.zero) (K.mul (corr K (expT K) 3 1) K.zero)) (K.mul (corr K (expT K) 3 2) K.zero)) (K.mul (corr K (expT K) 3 3) K.one)) := by
  rw [SCBFourExp1.four_03 K, SCBFourExp1.four_30 K, SCBFourExp1.four_13 K, SCBFourExp1.four_31 K, SCBFourExp1.four_23 K, SCBFourExp1.four_32 K, SCBFourExp1.four_33 K]
  lib_ring

end

end SCBFourWt1

#print axioms SCBFourWt1.fh_00
#print axioms SCBFourWt1.fh_01
#print axioms SCBFourWt1.fh_02
#print axioms SCBFourWt1.fh_03
#print axioms SCBFourWt1.fh_10
#print axioms SCBFourWt1.fh_11
#print axioms SCBFourWt1.fh_12
#print axioms SCBFourWt1.fh_13
#print axioms SCBFourWt1.fh_20
#print axioms SCBFourWt1.fh_21
#print axioms SCBFourWt1.fh_22
#print axioms SCBFourWt1.fh_23
#print axioms SCBFourWt1.fh_30
#print axioms SCBFourWt1.fh_31
#print axioms SCBFourWt1.fh_32
#print axioms SCBFourWt1.fh_33
