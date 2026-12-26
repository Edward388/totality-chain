/-
  lang/CancelSame — LGL Shimura step, piece E10 (toward assoc_all, step C1 continued: the cancellation law
  (P + Q) + (−Q) = P when x_P = x_Q). For P = (x, y_1), Q = (x, y_2) on the curve:
    if y_1 + y_2 = 0 then P + Q = O and O + (−Q) = (x, −y_2) = P;
    otherwise y_1 = y_2 (lang/ChordGroup.y_eq), P + Q = 2P = D, and D + (−P) = P: by lang/TangentCancel when
    x_D ≠ x, and when x_D = x the doubled point is D = −P (y_D = −y_1 from the tangent line) and the doubling of −P
    (slope −m) lands on P.
      (P + Q) + (−Q) = P                                                                             (cancel_same)
    ptA_eq', yD_at, cancel_same
  Lean 4 core plus lang/CancelTan, lang/TangentCancel; proofs by hand (lib_ring), no axioms.
-/
import lang.CancelTan
import lang.TangentCancel

namespace CancelSame

open DetChain LibRing ChordThird ChordPoint ChordRat TangentThird TangentPoint ChordGroup TangentCancel

section
variable {R : Type} (K : CRing R)

theorem ptA_eq' (a b c d : R) (h1 : a = c) (h2 : b = d) : (Pt.A a b : Pt R) = Pt.A c d := by
  rw [h1, h2]

/-- when the doubled point has x = x_1, its y is −y_1. -/
theorem yD_at (a2 x1 y1 m : R) (hx : x3t K (pp K a2 m) x1 = x1) : yD K a2 x1 y1 m = K.neg y1 := by
  unfold yD
  rw [hx]
  unfold cs
  lib_ring

/-- **(P + Q) + (−Q) = P** when x_P = x_Q. -/
theorem cancel_same (F : FD K) (a2 a4 a6 x y1 y2 : R) (h1 : K.mul y1 y1 = gc K a2 a4 a6 x)
    (h2 : K.mul y2 y2 = gc K a2 a4 a6 x) :
    padd K F a2 a4 (padd K F a2 a4 (Pt.A x y1) (Pt.A x y2)) (pneg K (Pt.A x y2)) = Pt.A x y1 := by
  show padd K F a2 a4 (addA K F a2 a4 x y1 x y2) (Pt.A x (K.neg y2)) = Pt.A x y1
  have z : F.isz (K.add x (K.neg x)) = true := isz_of_zero K F _ (by lib_ring)
  unfold addA
  rw [z]
  cases hy : F.isz (K.add y1 y2) with
  | true =>
    show Pt.A x (K.neg y2) = Pt.A x y1
    have k : K.neg y2 = K.add y1 (K.neg (K.add y1 y2)) := by lib_ring
    rw [k, F.hz _ hy]
    have k2 : K.add y1 (K.neg K.zero) = y1 := by lib_ring
    rw [k2]
  | false =>
    have he := F.hi _ hy
    have hyy := y_eq K a2 a4 a6 x y1 y2 _ h1 h2 he
    subst hyy
    show padd K F a2 a4 (tanP K a2 a4 x y1 (F.inv (K.add y1 y1))) (Pt.A x (K.neg y1)) = Pt.A x y1
    generalize F.inv (K.add y1 y1) = e at he ⊢
    show addA K F a2 a4 (x3t K (pp K a2 (tslope K a2 a4 x e)) x) (yD K a2 x y1 (tslope K a2 a4 x e)) x (K.neg y1)
      = Pt.A x y1
    generalize hm : tslope K a2 a4 x e = m
    unfold addA
    cases hX : F.isz (K.add (x3t K (pp K a2 m) x) (K.neg x)) with
    | false =>
      have hd := F.hi _ hX
      show chordP K a2 (x3t K (pp K a2 m) x) (yD K a2 x y1 m) x (K.neg y1)
          (F.inv (K.add (x3t K (pp K a2 m) x) (K.neg x))) = Pt.A x y1
      unfold chordP
      rw [tc_x K a2 x y1 m _ hd, tc_y K a2 x y1 m _ hd]
    | true =>
      have hxe : x3t K (pp K a2 m) x = x := eq_of_isz K F _ _ hX
      have hY := yD_at K a2 x y1 m hxe
      rw [hY, hxe]
      have nz : F.isz (K.add (K.neg y1) (K.neg y1)) = false := by
        have k : K.add (K.neg y1) (K.neg y1) = K.neg (K.add y1 y1) := by lib_ring
        rw [k, ChordGroupNeg.isz_neg K F]
        exact hy
      rw [nz]
      show tanP K a2 a4 x (K.neg y1) (F.inv (K.add (K.neg y1) (K.neg y1))) = Pt.A x y1
      have he2 := F.hi _ nz
      generalize F.inv (K.add (K.neg y1) (K.neg y1)) = e2 at he2 ⊢
      have ee : e2 = K.neg e := by
        have s1 : e2 = K.mul e2 (K.mul e (K.add y1 y1)) := by
          rw [he]
          lib_ring
        have s2 : K.mul e2 (K.mul e (K.add y1 y1)) = K.neg (K.mul e (K.mul e2 (K.add (K.neg y1) (K.neg y1)))) := by
          lib_ring
        rw [s1, s2, he2]
        lib_ring
      have ht : tslope K a2 a4 x e2 = K.neg m := by
        rw [ee, ← hm]
        unfold tslope
        lib_ring
      have hX2 : x3t K (pp K a2 (K.neg m)) x = x := by
        have k : x3t K (pp K a2 (K.neg m)) x = x3t K (pp K a2 m) x := by
          unfold x3t pp
          lib_ring
        rw [k, hxe]
      unfold tanP
      rw [ht, hX2]
      apply ptA_eq'
      · rfl
      · unfold cs
        lib_ring

end

end CancelSame

#print axioms CancelSame.ptA_eq'
#print axioms CancelSame.yD_at
#print axioms CancelSame.cancel_same
