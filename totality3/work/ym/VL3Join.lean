/-
  ym/VL3Join — T45, e8b-I: the lower polynomial LBAE is ≥ 0 on the whole region I with v = A²x ≥ 3
  (the v ≤ 3 part is the single/ball route).  From u = A·x ≤ 9/50 and A·(A·x) ≥ 3 one gets 9·A ≥ 150, so
  2·A ≥ 31: no small a (a ≤ 16) occurs, and the region is covered by the s-cell 1 (A ≤ 31 ≤ 2A, VL3Cell1) and
  A ≥ 31 (VL3Link).  Lean 4 core only, no axioms.
-/
import ym.VL3Link
import ym.VL3Cell1

namespace VL3Join

open DetChain LibRing SU2Char

variable {R : Type} (K : CRing R) (O : YMChain.ORing K)

/-- 150 ≤ 9·A from 50·A·x ≤ 9 and 3 ≤ A·(A·x) -/
theorem nine_A (h1 : O.le K.zero K.one) (A x : R) (hA0 : O.le K.zero A)
    (hu : O.le (K.mul (cN K 50) (K.mul A x)) (cN K 9)) (hv : O.le (cN K 3) (K.mul A (K.mul A x))) :
    O.le (cN K 150) (K.mul (cN K 9) A) := by
  have a1 := O.mul_le_mul_right _ _ (cN K 50) hv (B2Box.cN_nn K O h1 50)
  have a2 := O.mul_le_mul_right _ _ A hu hA0
  have e1 : K.mul (cN K 3) (cN K 50) = cN K 150 := (SU2CharExp.cN_mul K 3 50).symm
  have e2 : K.mul (K.mul A (K.mul A x)) (cN K 50) = K.mul (K.mul (cN K 50) (K.mul A x)) A := by
    generalize cN K 50 = c; lib_ring
  rw [e1, e2] at a1
  exact O.le_trans _ _ _ a1 a2

/-- 31 ≤ 2·A on the region -/
theorem two_A (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (A x : R) (hA0 : O.le K.zero A)
    (hu : O.le (K.mul (cN K 50) (K.mul A x)) (cN K 9)) (hv : O.le (cN K 3) (K.mul A (K.mul A x))) :
    O.le (cN K 31) (K.mul (cN K 2) A) := by
  have h150 := nine_A K O h1 A x hA0 hu hv
  have b1 := O.mul_le_mul_right _ _ (cN K 2) h150 (B2Box.cN_nn K O h1 2)
  -- cN 150 · cN 2 = cN 279 + cN 21
  have e1 : K.mul (cN K 150) (cN K 2) = K.add (cN K 279) (cN K 21) := by
    rw [← SU2CharExp.cN_mul]; exact SU2Char.cN_add K 279 21
  rw [e1] at b1
  have b2 : O.le (cN K 279) (K.add (cN K 279) (cN K 21)) := by
    have s := O.add_le_add _ _ _ _ (O.le_refl (cN K 279)) (B2Box.cN_nn K O h1 21)
    have e : K.add (cN K 279) K.zero = cN K 279 := by generalize cN K 279 = c; lib_ring
    rw [e] at s; exact s
  have b3 := O.le_trans _ _ _ b2 b1
  -- cN 279 = cN 9 · cN 31,  (cN 9 · A) · cN 2 = cN 9 · (cN 2 · A)
  have e2 : cN K 279 = K.mul (cN K 9) (cN K 31) := SU2CharExp.cN_mul K 9 31
  have e3 : K.mul (K.mul (cN K 9) A) (cN K 2) = K.mul (cN K 9) (K.mul (cN K 2) A) := by
    generalize cN K 9 = c; generalize cN K 2 = d; lib_ring
  rw [e2, e3] at b3
  have b4 := B2Box.sub_nn K O _ _ b3
  have e4 : K.add (K.mul (cN K 9) (K.mul (cN K 2) A)) (K.neg (K.mul (cN K 9) (cN K 31))) =
      K.mul (cN K 9) (K.add (K.mul (cN K 2) A) (K.neg (cN K 31))) := by
    generalize cN K 9 = c; generalize cN K 2 = d; generalize cN K 31 = f; lib_ring
  rw [e4] at b4
  have b5 := B2Box.nn_cancel K O _ _ (B2Box.pos_succ K O h1 h10 8) b4
  have s := O.add_le_add _ _ _ _ (O.le_refl (cN K 31)) b5
  have e5 : K.add (cN K 31) K.zero = cN K 31 := by generalize cN K 31 = f; lib_ring
  have e6 : K.add (cN K 31) (K.add (K.mul (cN K 2) A) (K.neg (cN K 31))) = K.mul (cN K 2) A := by
    generalize cN K 31 = f; generalize cN K 2 = d; lib_ring
  rw [e5, e6] at s
  exact s

/-- **LB ≥ 0 on region I** (A ≥ 0, x, X ≥ 0, 50·A·x ≤ 9, 4·X·x ≤ 1, A·(A·x) ≥ 3) -/
theorem lb_nn_I (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (A X x : R) (hA0 : O.le K.zero A)
    (hx : O.le K.zero x) (hX : O.le K.zero X)
    (hu : O.le (K.mul (cN K 50) (K.mul A x)) (cN K 9)) (ht : O.le (K.mul (cN K 4) (K.mul X x)) K.one)
    (hv : O.le (cN K 3) (K.mul A (K.mul A x))) :
    O.le K.zero (eval K (asg K [A, X, x]) VL3Link.LBAE) := by
  have h31 := two_A K O h1 h10 A x hA0 hu hv
  cases O.le_total A (cN K 31) with
  | inl h =>
    have e : K.mul (cN K 1) A = A := VL3Nn.m1 K A
    have hl0 : O.le (K.mul (cN K 1) A) (cN K 31) := by rw [e]; exact h
    exact VL3Cell1.lb_nn K O h1 h10 A X x ⟨hA0, hl0, h31, hx, hX, hu, ht⟩
  | inr h => exact VL3Link.lb_nn K O h1 h10 A X x ⟨h, hx, hX, hu, ht⟩

end VL3Join

#print axioms VL3Join.nine_A
#print axioms VL3Join.two_A
#print axioms VL3Join.lb_nn_I
