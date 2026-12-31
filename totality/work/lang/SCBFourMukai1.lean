/-
  lang/SCBFourMukai1 — SC_MAP step S11-B6, Fourier route (g = 1): the Fourier correspondence F of
  lang/SCBFourExp1 exchanges L and Λ up to sign (Mukai). On Λ(x, y) with the digits 0, 1, 2, 3 (1, x, y, x ∧ y),
  L = (∧ x y) sends e_0 to e_3 and Λ sends e_3 to e_0; with matrices acting by e_a ↦ Σ_c M_(a c) e_c,
      (F ∘ L)_(a c) = −(Λ ∘ F)_(a c)                                                               (fl_ac)
      (F ∘ Λ)_(a c) = −(L ∘ F)_(a c)                                                               (fa_ac)
  for all a, c (32 entries). With F algebraic this would write Λ = −F L F^(−1) as a composite of algebraic
  correspondences; the algebraicity of F for general g is the open part of B6 (this file does not close it).
    fl_00, fl_01, fl_02, fl_03, fl_10, fl_11, fl_12, fl_13, fl_20, fl_21, fl_22, fl_23, fl_30, fl_31, fl_32, fl_33, fa_00, fa_01, fa_02, fa_03, fa_10, fa_11, fa_12, fa_13, fa_20, fa_21, fa_22, fa_23, fa_30, fa_31, fa_32, fa_33
  Lean 4 core plus lang/SCBFourExp1; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBFourExp1

namespace SCBFourMukai1

open DetChain LibRing SCBExtMul SCBFourExp1

section
variable {R : Type} (K : CRing R)

theorem fl_00 : K.add (K.add (K.add (K.mul K.zero (corr K (expT K) 0 0)) (K.mul K.zero (corr K (expT K) 1 0))) (K.mul K.zero (corr K (expT K) 2 0))) (K.mul K.one (corr K (expT K) 3 0))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 0 0) K.zero) (K.mul (corr K (expT K) 0 1) K.zero)) (K.mul (corr K (expT K) 0 2) K.zero)) (K.mul (corr K (expT K) 0 3) K.one)) := by
  rw [SCBFourExp1.four_00 K, SCBFourExp1.four_10 K, SCBFourExp1.four_01 K, SCBFourExp1.four_20 K, SCBFourExp1.four_02 K, SCBFourExp1.four_30 K, SCBFourExp1.four_03 K]
  lib_ring

theorem fl_01 : K.add (K.add (K.add (K.mul K.zero (corr K (expT K) 0 1)) (K.mul K.zero (corr K (expT K) 1 1))) (K.mul K.zero (corr K (expT K) 2 1))) (K.mul K.one (corr K (expT K) 3 1))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 0 0) K.zero) (K.mul (corr K (expT K) 0 1) K.zero)) (K.mul (corr K (expT K) 0 2) K.zero)) (K.mul (corr K (expT K) 0 3) K.zero)) := by
  rw [SCBFourExp1.four_01 K, SCBFourExp1.four_00 K, SCBFourExp1.four_11 K, SCBFourExp1.four_21 K, SCBFourExp1.four_02 K, SCBFourExp1.four_31 K, SCBFourExp1.four_03 K]
  lib_ring

theorem fl_02 : K.add (K.add (K.add (K.mul K.zero (corr K (expT K) 0 2)) (K.mul K.zero (corr K (expT K) 1 2))) (K.mul K.zero (corr K (expT K) 2 2))) (K.mul K.one (corr K (expT K) 3 2))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 0 0) K.zero) (K.mul (corr K (expT K) 0 1) K.zero)) (K.mul (corr K (expT K) 0 2) K.zero)) (K.mul (corr K (expT K) 0 3) K.zero)) := by
  rw [SCBFourExp1.four_02 K, SCBFourExp1.four_00 K, SCBFourExp1.four_12 K, SCBFourExp1.four_01 K, SCBFourExp1.four_22 K, SCBFourExp1.four_32 K, SCBFourExp1.four_03 K]
  lib_ring

theorem fl_03 : K.add (K.add (K.add (K.mul K.zero (corr K (expT K) 0 3)) (K.mul K.zero (corr K (expT K) 1 3))) (K.mul K.zero (corr K (expT K) 2 3))) (K.mul K.one (corr K (expT K) 3 3))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 0 0) K.zero) (K.mul (corr K (expT K) 0 1) K.zero)) (K.mul (corr K (expT K) 0 2) K.zero)) (K.mul (corr K (expT K) 0 3) K.zero)) := by
  rw [SCBFourExp1.four_03 K, SCBFourExp1.four_00 K, SCBFourExp1.four_13 K, SCBFourExp1.four_01 K, SCBFourExp1.four_23 K, SCBFourExp1.four_02 K, SCBFourExp1.four_33 K]
  lib_ring

theorem fl_10 : K.add (K.add (K.add (K.mul K.zero (corr K (expT K) 0 0)) (K.mul K.zero (corr K (expT K) 1 0))) (K.mul K.zero (corr K (expT K) 2 0))) (K.mul K.zero (corr K (expT K) 3 0))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 1 0) K.zero) (K.mul (corr K (expT K) 1 1) K.zero)) (K.mul (corr K (expT K) 1 2) K.zero)) (K.mul (corr K (expT K) 1 3) K.one)) := by
  rw [SCBFourExp1.four_00 K, SCBFourExp1.four_10 K, SCBFourExp1.four_11 K, SCBFourExp1.four_20 K, SCBFourExp1.four_12 K, SCBFourExp1.four_30 K, SCBFourExp1.four_13 K]
  lib_ring

theorem fl_11 : K.add (K.add (K.add (K.mul K.zero (corr K (expT K) 0 1)) (K.mul K.zero (corr K (expT K) 1 1))) (K.mul K.zero (corr K (expT K) 2 1))) (K.mul K.zero (corr K (expT K) 3 1))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 1 0) K.zero) (K.mul (corr K (expT K) 1 1) K.zero)) (K.mul (corr K (expT K) 1 2) K.zero)) (K.mul (corr K (expT K) 1 3) K.zero)) := by
  rw [SCBFourExp1.four_01 K, SCBFourExp1.four_10 K, SCBFourExp1.four_11 K, SCBFourExp1.four_21 K, SCBFourExp1.four_12 K, SCBFourExp1.four_31 K, SCBFourExp1.four_13 K]
  lib_ring

theorem fl_12 : K.add (K.add (K.add (K.mul K.zero (corr K (expT K) 0 2)) (K.mul K.zero (corr K (expT K) 1 2))) (K.mul K.zero (corr K (expT K) 2 2))) (K.mul K.zero (corr K (expT K) 3 2))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 1 0) K.zero) (K.mul (corr K (expT K) 1 1) K.zero)) (K.mul (corr K (expT K) 1 2) K.zero)) (K.mul (corr K (expT K) 1 3) K.zero)) := by
  rw [SCBFourExp1.four_02 K, SCBFourExp1.four_10 K, SCBFourExp1.four_12 K, SCBFourExp1.four_11 K, SCBFourExp1.four_22 K, SCBFourExp1.four_32 K, SCBFourExp1.four_13 K]
  lib_ring

theorem fl_13 : K.add (K.add (K.add (K.mul K.zero (corr K (expT K) 0 3)) (K.mul K.zero (corr K (expT K) 1 3))) (K.mul K.zero (corr K (expT K) 2 3))) (K.mul K.zero (corr K (expT K) 3 3))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 1 0) K.zero) (K.mul (corr K (expT K) 1 1) K.zero)) (K.mul (corr K (expT K) 1 2) K.zero)) (K.mul (corr K (expT K) 1 3) K.zero)) := by
  rw [SCBFourExp1.four_03 K, SCBFourExp1.four_10 K, SCBFourExp1.four_13 K, SCBFourExp1.four_11 K, SCBFourExp1.four_23 K, SCBFourExp1.four_12 K, SCBFourExp1.four_33 K]
  lib_ring

theorem fl_20 : K.add (K.add (K.add (K.mul K.zero (corr K (expT K) 0 0)) (K.mul K.zero (corr K (expT K) 1 0))) (K.mul K.zero (corr K (expT K) 2 0))) (K.mul K.zero (corr K (expT K) 3 0))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 2 0) K.zero) (K.mul (corr K (expT K) 2 1) K.zero)) (K.mul (corr K (expT K) 2 2) K.zero)) (K.mul (corr K (expT K) 2 3) K.one)) := by
  rw [SCBFourExp1.four_00 K, SCBFourExp1.four_20 K, SCBFourExp1.four_10 K, SCBFourExp1.four_21 K, SCBFourExp1.four_22 K, SCBFourExp1.four_30 K, SCBFourExp1.four_23 K]
  lib_ring

theorem fl_21 : K.add (K.add (K.add (K.mul K.zero (corr K (expT K) 0 1)) (K.mul K.zero (corr K (expT K) 1 1))) (K.mul K.zero (corr K (expT K) 2 1))) (K.mul K.zero (corr K (expT K) 3 1))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 2 0) K.zero) (K.mul (corr K (expT K) 2 1) K.zero)) (K.mul (corr K (expT K) 2 2) K.zero)) (K.mul (corr K (expT K) 2 3) K.zero)) := by
  rw [SCBFourExp1.four_01 K, SCBFourExp1.four_20 K, SCBFourExp1.four_11 K, SCBFourExp1.four_21 K, SCBFourExp1.four_22 K, SCBFourExp1.four_31 K, SCBFourExp1.four_23 K]
  lib_ring

theorem fl_22 : K.add (K.add (K.add (K.mul K.zero (corr K (expT K) 0 2)) (K.mul K.zero (corr K (expT K) 1 2))) (K.mul K.zero (corr K (expT K) 2 2))) (K.mul K.zero (corr K (expT K) 3 2))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 2 0) K.zero) (K.mul (corr K (expT K) 2 1) K.zero)) (K.mul (corr K (expT K) 2 2) K.zero)) (K.mul (corr K (expT K) 2 3) K.zero)) := by
  rw [SCBFourExp1.four_02 K, SCBFourExp1.four_20 K, SCBFourExp1.four_12 K, SCBFourExp1.four_21 K, SCBFourExp1.four_22 K, SCBFourExp1.four_32 K, SCBFourExp1.four_23 K]
  lib_ring

theorem fl_23 : K.add (K.add (K.add (K.mul K.zero (corr K (expT K) 0 3)) (K.mul K.zero (corr K (expT K) 1 3))) (K.mul K.zero (corr K (expT K) 2 3))) (K.mul K.zero (corr K (expT K) 3 3))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 2 0) K.zero) (K.mul (corr K (expT K) 2 1) K.zero)) (K.mul (corr K (expT K) 2 2) K.zero)) (K.mul (corr K (expT K) 2 3) K.zero)) := by
  rw [SCBFourExp1.four_03 K, SCBFourExp1.four_20 K, SCBFourExp1.four_13 K, SCBFourExp1.four_21 K, SCBFourExp1.four_23 K, SCBFourExp1.four_22 K, SCBFourExp1.four_33 K]
  lib_ring

theorem fl_30 : K.add (K.add (K.add (K.mul K.zero (corr K (expT K) 0 0)) (K.mul K.zero (corr K (expT K) 1 0))) (K.mul K.zero (corr K (expT K) 2 0))) (K.mul K.zero (corr K (expT K) 3 0))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 3 0) K.zero) (K.mul (corr K (expT K) 3 1) K.zero)) (K.mul (corr K (expT K) 3 2) K.zero)) (K.mul (corr K (expT K) 3 3) K.one)) := by
  rw [SCBFourExp1.four_00 K, SCBFourExp1.four_30 K, SCBFourExp1.four_10 K, SCBFourExp1.four_31 K, SCBFourExp1.four_20 K, SCBFourExp1.four_32 K, SCBFourExp1.four_33 K]
  lib_ring

theorem fl_31 : K.add (K.add (K.add (K.mul K.zero (corr K (expT K) 0 1)) (K.mul K.zero (corr K (expT K) 1 1))) (K.mul K.zero (corr K (expT K) 2 1))) (K.mul K.zero (corr K (expT K) 3 1))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 3 0) K.zero) (K.mul (corr K (expT K) 3 1) K.zero)) (K.mul (corr K (expT K) 3 2) K.zero)) (K.mul (corr K (expT K) 3 3) K.zero)) := by
  rw [SCBFourExp1.four_01 K, SCBFourExp1.four_30 K, SCBFourExp1.four_11 K, SCBFourExp1.four_31 K, SCBFourExp1.four_21 K, SCBFourExp1.four_32 K, SCBFourExp1.four_33 K]
  lib_ring

theorem fl_32 : K.add (K.add (K.add (K.mul K.zero (corr K (expT K) 0 2)) (K.mul K.zero (corr K (expT K) 1 2))) (K.mul K.zero (corr K (expT K) 2 2))) (K.mul K.zero (corr K (expT K) 3 2))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 3 0) K.zero) (K.mul (corr K (expT K) 3 1) K.zero)) (K.mul (corr K (expT K) 3 2) K.zero)) (K.mul (corr K (expT K) 3 3) K.zero)) := by
  rw [SCBFourExp1.four_02 K, SCBFourExp1.four_30 K, SCBFourExp1.four_12 K, SCBFourExp1.four_31 K, SCBFourExp1.four_22 K, SCBFourExp1.four_32 K, SCBFourExp1.four_33 K]
  lib_ring

theorem fl_33 : K.add (K.add (K.add (K.mul K.zero (corr K (expT K) 0 3)) (K.mul K.zero (corr K (expT K) 1 3))) (K.mul K.zero (corr K (expT K) 2 3))) (K.mul K.zero (corr K (expT K) 3 3))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 3 0) K.zero) (K.mul (corr K (expT K) 3 1) K.zero)) (K.mul (corr K (expT K) 3 2) K.zero)) (K.mul (corr K (expT K) 3 3) K.zero)) := by
  rw [SCBFourExp1.four_03 K, SCBFourExp1.four_30 K, SCBFourExp1.four_13 K, SCBFourExp1.four_31 K, SCBFourExp1.four_23 K, SCBFourExp1.four_32 K, SCBFourExp1.four_33 K]
  lib_ring

theorem fa_00 : K.add (K.add (K.add (K.mul K.zero (corr K (expT K) 0 0)) (K.mul K.zero (corr K (expT K) 1 0))) (K.mul K.zero (corr K (expT K) 2 0))) (K.mul K.zero (corr K (expT K) 3 0))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 0 0) K.zero) (K.mul (corr K (expT K) 0 1) K.zero)) (K.mul (corr K (expT K) 0 2) K.zero)) (K.mul (corr K (expT K) 0 3) K.zero)) := by
  rw [SCBFourExp1.four_00 K, SCBFourExp1.four_10 K, SCBFourExp1.four_01 K, SCBFourExp1.four_20 K, SCBFourExp1.four_02 K, SCBFourExp1.four_30 K, SCBFourExp1.four_03 K]
  lib_ring

theorem fa_01 : K.add (K.add (K.add (K.mul K.zero (corr K (expT K) 0 1)) (K.mul K.zero (corr K (expT K) 1 1))) (K.mul K.zero (corr K (expT K) 2 1))) (K.mul K.zero (corr K (expT K) 3 1))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 0 0) K.zero) (K.mul (corr K (expT K) 0 1) K.zero)) (K.mul (corr K (expT K) 0 2) K.zero)) (K.mul (corr K (expT K) 0 3) K.zero)) := by
  rw [SCBFourExp1.four_01 K, SCBFourExp1.four_00 K, SCBFourExp1.four_11 K, SCBFourExp1.four_21 K, SCBFourExp1.four_02 K, SCBFourExp1.four_31 K, SCBFourExp1.four_03 K]
  lib_ring

theorem fa_02 : K.add (K.add (K.add (K.mul K.zero (corr K (expT K) 0 2)) (K.mul K.zero (corr K (expT K) 1 2))) (K.mul K.zero (corr K (expT K) 2 2))) (K.mul K.zero (corr K (expT K) 3 2))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 0 0) K.zero) (K.mul (corr K (expT K) 0 1) K.zero)) (K.mul (corr K (expT K) 0 2) K.zero)) (K.mul (corr K (expT K) 0 3) K.zero)) := by
  rw [SCBFourExp1.four_02 K, SCBFourExp1.four_00 K, SCBFourExp1.four_12 K, SCBFourExp1.four_01 K, SCBFourExp1.four_22 K, SCBFourExp1.four_32 K, SCBFourExp1.four_03 K]
  lib_ring

theorem fa_03 : K.add (K.add (K.add (K.mul K.zero (corr K (expT K) 0 3)) (K.mul K.zero (corr K (expT K) 1 3))) (K.mul K.zero (corr K (expT K) 2 3))) (K.mul K.zero (corr K (expT K) 3 3))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 0 0) K.one) (K.mul (corr K (expT K) 0 1) K.zero)) (K.mul (corr K (expT K) 0 2) K.zero)) (K.mul (corr K (expT K) 0 3) K.zero)) := by
  rw [SCBFourExp1.four_03 K, SCBFourExp1.four_00 K, SCBFourExp1.four_13 K, SCBFourExp1.four_01 K, SCBFourExp1.four_23 K, SCBFourExp1.four_02 K, SCBFourExp1.four_33 K]
  lib_ring

theorem fa_10 : K.add (K.add (K.add (K.mul K.zero (corr K (expT K) 0 0)) (K.mul K.zero (corr K (expT K) 1 0))) (K.mul K.zero (corr K (expT K) 2 0))) (K.mul K.zero (corr K (expT K) 3 0))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 1 0) K.zero) (K.mul (corr K (expT K) 1 1) K.zero)) (K.mul (corr K (expT K) 1 2) K.zero)) (K.mul (corr K (expT K) 1 3) K.zero)) := by
  rw [SCBFourExp1.four_00 K, SCBFourExp1.four_10 K, SCBFourExp1.four_11 K, SCBFourExp1.four_20 K, SCBFourExp1.four_12 K, SCBFourExp1.four_30 K, SCBFourExp1.four_13 K]
  lib_ring

theorem fa_11 : K.add (K.add (K.add (K.mul K.zero (corr K (expT K) 0 1)) (K.mul K.zero (corr K (expT K) 1 1))) (K.mul K.zero (corr K (expT K) 2 1))) (K.mul K.zero (corr K (expT K) 3 1))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 1 0) K.zero) (K.mul (corr K (expT K) 1 1) K.zero)) (K.mul (corr K (expT K) 1 2) K.zero)) (K.mul (corr K (expT K) 1 3) K.zero)) := by
  rw [SCBFourExp1.four_01 K, SCBFourExp1.four_10 K, SCBFourExp1.four_11 K, SCBFourExp1.four_21 K, SCBFourExp1.four_12 K, SCBFourExp1.four_31 K, SCBFourExp1.four_13 K]
  lib_ring

theorem fa_12 : K.add (K.add (K.add (K.mul K.zero (corr K (expT K) 0 2)) (K.mul K.zero (corr K (expT K) 1 2))) (K.mul K.zero (corr K (expT K) 2 2))) (K.mul K.zero (corr K (expT K) 3 2))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 1 0) K.zero) (K.mul (corr K (expT K) 1 1) K.zero)) (K.mul (corr K (expT K) 1 2) K.zero)) (K.mul (corr K (expT K) 1 3) K.zero)) := by
  rw [SCBFourExp1.four_02 K, SCBFourExp1.four_10 K, SCBFourExp1.four_12 K, SCBFourExp1.four_11 K, SCBFourExp1.four_22 K, SCBFourExp1.four_32 K, SCBFourExp1.four_13 K]
  lib_ring

theorem fa_13 : K.add (K.add (K.add (K.mul K.zero (corr K (expT K) 0 3)) (K.mul K.zero (corr K (expT K) 1 3))) (K.mul K.zero (corr K (expT K) 2 3))) (K.mul K.zero (corr K (expT K) 3 3))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 1 0) K.one) (K.mul (corr K (expT K) 1 1) K.zero)) (K.mul (corr K (expT K) 1 2) K.zero)) (K.mul (corr K (expT K) 1 3) K.zero)) := by
  rw [SCBFourExp1.four_03 K, SCBFourExp1.four_10 K, SCBFourExp1.four_13 K, SCBFourExp1.four_11 K, SCBFourExp1.four_23 K, SCBFourExp1.four_12 K, SCBFourExp1.four_33 K]
  lib_ring

theorem fa_20 : K.add (K.add (K.add (K.mul K.zero (corr K (expT K) 0 0)) (K.mul K.zero (corr K (expT K) 1 0))) (K.mul K.zero (corr K (expT K) 2 0))) (K.mul K.zero (corr K (expT K) 3 0))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 2 0) K.zero) (K.mul (corr K (expT K) 2 1) K.zero)) (K.mul (corr K (expT K) 2 2) K.zero)) (K.mul (corr K (expT K) 2 3) K.zero)) := by
  rw [SCBFourExp1.four_00 K, SCBFourExp1.four_20 K, SCBFourExp1.four_10 K, SCBFourExp1.four_21 K, SCBFourExp1.four_22 K, SCBFourExp1.four_30 K, SCBFourExp1.four_23 K]
  lib_ring

theorem fa_21 : K.add (K.add (K.add (K.mul K.zero (corr K (expT K) 0 1)) (K.mul K.zero (corr K (expT K) 1 1))) (K.mul K.zero (corr K (expT K) 2 1))) (K.mul K.zero (corr K (expT K) 3 1))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 2 0) K.zero) (K.mul (corr K (expT K) 2 1) K.zero)) (K.mul (corr K (expT K) 2 2) K.zero)) (K.mul (corr K (expT K) 2 3) K.zero)) := by
  rw [SCBFourExp1.four_01 K, SCBFourExp1.four_20 K, SCBFourExp1.four_11 K, SCBFourExp1.four_21 K, SCBFourExp1.four_22 K, SCBFourExp1.four_31 K, SCBFourExp1.four_23 K]
  lib_ring

theorem fa_22 : K.add (K.add (K.add (K.mul K.zero (corr K (expT K) 0 2)) (K.mul K.zero (corr K (expT K) 1 2))) (K.mul K.zero (corr K (expT K) 2 2))) (K.mul K.zero (corr K (expT K) 3 2))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 2 0) K.zero) (K.mul (corr K (expT K) 2 1) K.zero)) (K.mul (corr K (expT K) 2 2) K.zero)) (K.mul (corr K (expT K) 2 3) K.zero)) := by
  rw [SCBFourExp1.four_02 K, SCBFourExp1.four_20 K, SCBFourExp1.four_12 K, SCBFourExp1.four_21 K, SCBFourExp1.four_22 K, SCBFourExp1.four_32 K, SCBFourExp1.four_23 K]
  lib_ring

theorem fa_23 : K.add (K.add (K.add (K.mul K.zero (corr K (expT K) 0 3)) (K.mul K.zero (corr K (expT K) 1 3))) (K.mul K.zero (corr K (expT K) 2 3))) (K.mul K.zero (corr K (expT K) 3 3))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 2 0) K.one) (K.mul (corr K (expT K) 2 1) K.zero)) (K.mul (corr K (expT K) 2 2) K.zero)) (K.mul (corr K (expT K) 2 3) K.zero)) := by
  rw [SCBFourExp1.four_03 K, SCBFourExp1.four_20 K, SCBFourExp1.four_13 K, SCBFourExp1.four_21 K, SCBFourExp1.four_23 K, SCBFourExp1.four_22 K, SCBFourExp1.four_33 K]
  lib_ring

theorem fa_30 : K.add (K.add (K.add (K.mul K.one (corr K (expT K) 0 0)) (K.mul K.zero (corr K (expT K) 1 0))) (K.mul K.zero (corr K (expT K) 2 0))) (K.mul K.zero (corr K (expT K) 3 0))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 3 0) K.zero) (K.mul (corr K (expT K) 3 1) K.zero)) (K.mul (corr K (expT K) 3 2) K.zero)) (K.mul (corr K (expT K) 3 3) K.zero)) := by
  rw [SCBFourExp1.four_00 K, SCBFourExp1.four_30 K, SCBFourExp1.four_10 K, SCBFourExp1.four_31 K, SCBFourExp1.four_20 K, SCBFourExp1.four_32 K, SCBFourExp1.four_33 K]
  lib_ring

theorem fa_31 : K.add (K.add (K.add (K.mul K.one (corr K (expT K) 0 1)) (K.mul K.zero (corr K (expT K) 1 1))) (K.mul K.zero (corr K (expT K) 2 1))) (K.mul K.zero (corr K (expT K) 3 1))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 3 0) K.zero) (K.mul (corr K (expT K) 3 1) K.zero)) (K.mul (corr K (expT K) 3 2) K.zero)) (K.mul (corr K (expT K) 3 3) K.zero)) := by
  rw [SCBFourExp1.four_01 K, SCBFourExp1.four_30 K, SCBFourExp1.four_11 K, SCBFourExp1.four_31 K, SCBFourExp1.four_21 K, SCBFourExp1.four_32 K, SCBFourExp1.four_33 K]
  lib_ring

theorem fa_32 : K.add (K.add (K.add (K.mul K.one (corr K (expT K) 0 2)) (K.mul K.zero (corr K (expT K) 1 2))) (K.mul K.zero (corr K (expT K) 2 2))) (K.mul K.zero (corr K (expT K) 3 2))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 3 0) K.zero) (K.mul (corr K (expT K) 3 1) K.zero)) (K.mul (corr K (expT K) 3 2) K.zero)) (K.mul (corr K (expT K) 3 3) K.zero)) := by
  rw [SCBFourExp1.four_02 K, SCBFourExp1.four_30 K, SCBFourExp1.four_12 K, SCBFourExp1.four_31 K, SCBFourExp1.four_22 K, SCBFourExp1.four_32 K, SCBFourExp1.four_33 K]
  lib_ring

theorem fa_33 : K.add (K.add (K.add (K.mul K.one (corr K (expT K) 0 3)) (K.mul K.zero (corr K (expT K) 1 3))) (K.mul K.zero (corr K (expT K) 2 3))) (K.mul K.zero (corr K (expT K) 3 3))
    = K.neg (K.add (K.add (K.add (K.mul (corr K (expT K) 3 0) K.one) (K.mul (corr K (expT K) 3 1) K.zero)) (K.mul (corr K (expT K) 3 2) K.zero)) (K.mul (corr K (expT K) 3 3) K.zero)) := by
  rw [SCBFourExp1.four_03 K, SCBFourExp1.four_30 K, SCBFourExp1.four_13 K, SCBFourExp1.four_31 K, SCBFourExp1.four_23 K, SCBFourExp1.four_32 K, SCBFourExp1.four_33 K]
  lib_ring

end

end SCBFourMukai1

#print axioms SCBFourMukai1.fl_00
#print axioms SCBFourMukai1.fl_01
#print axioms SCBFourMukai1.fl_02
#print axioms SCBFourMukai1.fl_03
#print axioms SCBFourMukai1.fl_10
#print axioms SCBFourMukai1.fl_11
#print axioms SCBFourMukai1.fl_12
#print axioms SCBFourMukai1.fl_13
#print axioms SCBFourMukai1.fl_20
#print axioms SCBFourMukai1.fl_21
#print axioms SCBFourMukai1.fl_22
#print axioms SCBFourMukai1.fl_23
#print axioms SCBFourMukai1.fl_30
#print axioms SCBFourMukai1.fl_31
#print axioms SCBFourMukai1.fl_32
#print axioms SCBFourMukai1.fl_33
#print axioms SCBFourMukai1.fa_00
#print axioms SCBFourMukai1.fa_01
#print axioms SCBFourMukai1.fa_02
#print axioms SCBFourMukai1.fa_03
#print axioms SCBFourMukai1.fa_10
#print axioms SCBFourMukai1.fa_11
#print axioms SCBFourMukai1.fa_12
#print axioms SCBFourMukai1.fa_13
#print axioms SCBFourMukai1.fa_20
#print axioms SCBFourMukai1.fa_21
#print axioms SCBFourMukai1.fa_22
#print axioms SCBFourMukai1.fa_23
#print axioms SCBFourMukai1.fa_30
#print axioms SCBFourMukai1.fa_31
#print axioms SCBFourMukai1.fa_32
#print axioms SCBFourMukai1.fa_33
