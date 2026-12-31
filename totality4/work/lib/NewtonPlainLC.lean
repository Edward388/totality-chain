/-
  lib/NewtonPlainLC.lean — T46 shared library (G1053): plain log-concavity of elementary symmetric polynomials.

  Ordered commutative ring (YMChain.ORing) with 1 ≠ 0, no sign assumptions on the numbers:
    lc_of          c₁ X ≤ c₂ Y, c₂ ≤ c₁, 0 ≤ c₁ ≠ 0, 0 ≤ Y  ⇒  X ≤ Y
    plain_lc1      e₂ ≤ e₁²
    plain_lc2…5    e_{k−1} e_{k+1} ≤ e_k²   (k = 2, …, 5, any number of elements)
  From Newton's inequalities (LibNewtonK1 … K5): k(k+1)(n−k+1) ≥ k²(n−k).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NewtonK3
import lib.NewtonK4
import lib.NewtonK5
import lib.LCProd

namespace LibNewtonPlainLC
open DetChain LibRing YMChain LibNewtonK1 LibNewtonK2 LibNewtonK3Prep LibNewtonK4Prep LibNewtonK5Prep LibPascalLC LibLCHeat

variable {R : Type} (K : CRing R) (O : ORing K)

theorem lc_of (c1 c2 X Y : R) (h0 : O.le K.zero c1) (h1 : c1 ≠ K.zero) (hle : O.le c2 c1) (hY : O.le K.zero Y)
    (h : O.le (K.mul c1 X) (K.mul c2 Y)) : O.le X Y := by
  cases O.le_total K.zero X with
  | inl hX =>
    have h2 := O.le_trans _ _ _ h (O.mul_le_mul_right _ _ _ hle hY)
    exact O.pos_cancel _ _ _ h0 h1 (congr_le K O (by lib_ring) (by lib_ring) h2)
  | inr hX => exact O.le_trans _ _ _ hX hY

theorem coef_nonneg (a m : Nat) : O.le K.zero (K.mul (castN K a) (K.add (castN K m) K.one)) :=
  O.mul_nonneg _ _ (castN_nonneg K O a)
    (congr_le K O (show K.add K.zero K.zero = K.zero by lib_ring) rfl (O.add_le_add _ _ _ _ (castN_nonneg K O m) (zero_le_one K O)))

include O in
theorem coef_ne_zero (h10 : K.one ≠ K.zero) (a m : Nat) : K.mul (castN K (a + 1)) (K.add (castN K m) K.one) ≠ K.zero :=
  LibLCProd.mul_ne_zero_nn K O _ _ (castN_nonneg K O _) (castN_succ_ne_zero K O h10 a)
    (fun e => castN_succ_ne_zero K O h10 m (by rw [show castN K (m + 1) = K.add (castN K m) K.one by show K.add K.one (castN K m) = _; lib_ring]; exact e))

theorem coef_le (a b d m : Nat)
    (e : K.mul (castN K a) (K.add (castN K m) K.one) = K.add (K.mul (castN K b) (castN K m)) (K.add (K.mul (castN K d) (castN K m)) (castN K a))) :
    O.le (K.mul (castN K b) (castN K m)) (K.mul (castN K a) (K.add (castN K m) K.one)) := by
  rw [e]
  exact congr_le K O (show K.add (K.mul (castN K b) (castN K m)) K.zero = K.mul (castN K b) (castN K m) by lib_ring) rfl
    (O.add_le_add _ _ _ _ (O.le_refl _)
      (LibNewtonK2.nn_add K O (O.mul_nonneg _ _ (castN_nonneg K O d) (castN_nonneg K O m)) (castN_nonneg K O a)))

/-- **Plain log-concavity at k = 1**: e₂ ≤ e₁² for any m + 1 elements. -/
theorem plain_lc1 (h10 : K.one ≠ K.zero) (m : Nat) (l : List R) (hl : l.length = m + 1) :
    O.le (e2 K l) (K.mul (s1 K l) (s1 K l)) :=
  lc_of K O _ _ _ _ (coef_nonneg K O 2 m) (coef_ne_zero K O h10 1 m)
    (coef_le K O 2 1 1 m (by lib_ring)) (sq_nn K O _)
    (congr_le K O (show K.mul (castN K (m + 1)) (K.add (e2 K l) (e2 K l)) = K.mul (K.mul (castN K 2) (K.add (castN K m) K.one)) (e2 K l) by
        show K.mul (K.add K.one (castN K m)) _ = _; lib_ring)
      (show K.mul (castN K m) (K.mul (s1 K l) (s1 K l)) = K.mul (K.mul (castN K 1) (castN K m)) (K.mul (s1 K l) (s1 K l)) by lib_ring)
      (newton_k1 K O m l hl))

/-- **Plain log-concavity at k = 2**: e_1 e_3 ≤ e_2² for any m + 2 elements (no sign assumptions). -/
theorem plain_lc2 (h10 : K.one ≠ K.zero) (m : Nat) (l : List R) (hl : l.length = m + 2) :
    O.le (K.mul (s1 K l) (e3 K l)) (K.mul (e2 K l) (e2 K l)) :=
  lc_of K O _ _ _ _ (coef_nonneg K O 3 m) (coef_ne_zero K O h10 2 m)
    (coef_le K O 3 2 1 m (by lib_ring)) (sq_nn K O _) (LibNewtonK2.newton_k2 K O h10 m l hl)

/-- **Plain log-concavity at k = 3**: e_2 e_4 ≤ e_3² for any m + 3 elements (no sign assumptions). -/
theorem plain_lc3 (h10 : K.one ≠ K.zero) (m : Nat) (l : List R) (hl : l.length = m + 3) :
    O.le (K.mul (e2 K l) (e4 K l)) (K.mul (e3 K l) (e3 K l)) :=
  lc_of K O _ _ _ _ (coef_nonneg K O 12 m) (coef_ne_zero K O h10 11 m)
    (coef_le K O 12 9 3 m (by lib_ring)) (sq_nn K O _) (LibNewtonK3.newton_k3 K O h10 m l hl)

/-- **Plain log-concavity at k = 4**: e_3 e_5 ≤ e_4² for any m + 4 elements (no sign assumptions). -/
theorem plain_lc4 (h10 : K.one ≠ K.zero) (m : Nat) (l : List R) (hl : l.length = m + 4) :
    O.le (K.mul (e3 K l) (e5 K l)) (K.mul (e4 K l) (e4 K l)) :=
  lc_of K O _ _ _ _ (coef_nonneg K O 20 m) (coef_ne_zero K O h10 19 m)
    (coef_le K O 20 16 4 m (by lib_ring)) (sq_nn K O _) (LibNewtonK4.newton_k4 K O h10 m l hl)

/-- **Plain log-concavity at k = 5**: e_4 e_6 ≤ e_5² for any m + 5 elements (no sign assumptions). -/
theorem plain_lc5 (h10 : K.one ≠ K.zero) (m : Nat) (l : List R) (hl : l.length = m + 5) :
    O.le (K.mul (e4 K l) (e6 K l)) (K.mul (e5 K l) (e5 K l)) :=
  lc_of K O _ _ _ _ (coef_nonneg K O 30 m) (coef_ne_zero K O h10 29 m)
    (coef_le K O 30 25 5 m (by lib_ring)) (sq_nn K O _) (LibNewtonK5.newton_k5 K O h10 m l hl)

end LibNewtonPlainLC

#print axioms LibNewtonPlainLC.plain_lc1
#print axioms LibNewtonPlainLC.plain_lc3
#print axioms LibNewtonPlainLC.plain_lc5

#print axioms LibNewtonPlainLC.lc_of
#print axioms LibNewtonPlainLC.coef_nonneg
#print axioms LibNewtonPlainLC.coef_ne_zero
#print axioms LibNewtonPlainLC.coef_le
#print axioms LibNewtonPlainLC.plain_lc2
#print axioms LibNewtonPlainLC.plain_lc4
