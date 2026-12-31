/-
  lang/ChordGroupD2 — LGL Shimura step, piece E10 (toward assoc_all: the position R = 2P of the tangent case, for the
  group law lang/ChordGroup). On a curve nonsingular at its points of order 2 (lang/CancelFull), for every point P,
      (P + P) + (P + P) = P + (P + (P + P))                                                          (d2)
  P = O and P of order 2 directly; 2P = P is impossible, 2P = −P (3P = O), P + 2P = P (impossible), P + 2P = −P
  (4P = O) and 2P of order 2 by cancellation; otherwise lang/AssocDbl2 (x_two_two, y_two_two).
    d2
  Lean 4 core plus lang/AssocDbl2, lang/ChordGroupTan; proofs by case analysis and rewriting, no axioms.
-/
import lang.AssocDbl2
import lang.ChordGroupTan

namespace ChordGroupD2

open DetChain LibRing ChordThird ChordPoint ChordRat TangentThird TangentPoint ChordGroup ChordGroupNeg AssocNeg

section
variable {R : Type} (K : CRing R)

/-- **(P + P) + (P + P) = P + (P + (P + P)).** -/
theorem d2 (F : FD K) (a2 a4 a6 : R)
    (hns : ∀ x y : R, K.mul y y = gc K a2 a4 a6 x → F.isz (K.add y y) = true → F.isz (dg K a2 a4 x) = false)
    (P : Pt R) (hP : OnC K a2 a4 a6 P) :
    padd K F a2 a4 (padd K F a2 a4 P P) (padd K F a2 a4 P P)
      = padd K F a2 a4 P (padd K F a2 a4 P (padd K F a2 a4 P P)) := by
  cases P with
  | O => rfl
  | A x1 y1 =>
  cases hy : F.isz (K.add y1 y1) with
  | true =>
    have hz : K.add y1 y1 = K.zero := F.hz _ hy
    rw [ChordTwoTors.dbl_zero K F a2 a4 x1 y1 hz, add_O_l K F a2 a4 Pt.O, add_O_r K F a2 a4 (Pt.A x1 y1),
      ChordTwoTors.dbl_zero K F a2 a4 x1 y1 hz]
  | false =>
  have hD : (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)) = Pt.A (AssocDbl2.xS K a2 a4 x1 (F.inv (K.add y1 y1))) (AssocDbl2.yS K a2 a4 x1 y1 (F.inv (K.add y1 y1))) := ChordGroupTanG.sum_tan K F a2 a4 x1 y1 hy
  have oD := on_add K F a2 a4 a6 (Pt.A x1 y1) (Pt.A x1 y1) hP hP
  cases hx : F.isz (K.add x1 (K.neg (AssocDbl2.xS K a2 a4 x1 (F.inv (K.add y1 y1))))) with
  | true =>
    have ex := eq_of_isz K F x1 (AssocDbl2.xS K a2 a4 x1 (F.inv (K.add y1 y1))) hx
    cases ChordGroupTan.same_pt K F a2 a4 a6 (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)) (Pt.A x1 y1) (AssocDbl2.xS K a2 a4 x1 (F.inv (K.add y1 y1))) (AssocDbl2.yS K a2 a4 x1 y1 (F.inv (K.add y1 y1))) x1 y1 hD rfl ex.symm oD hP with
    | inl k =>
      have c := CancelFull.cancel_full K F a2 a4 a6 hns (Pt.A x1 y1) (Pt.A x1 y1) hP hP
      rw [k, add_neg K F a2 a4 (Pt.A x1 y1)] at c
      exact False.elim (ChordGroupTan.a_ne_o x1 y1 c.symm)
    | inr k =>
      rw [k, add_neg K F a2 a4 (Pt.A x1 y1), add_O_r K F a2 a4 (Pt.A x1 y1), ← pneg_add K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1), k, neg_neg K (Pt.A x1 y1)]
  | false =>
  have hT : (padd K F a2 a4 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1))) = Pt.A (x3 K (pp K a2 (slope K y1 (AssocDbl2.yS K a2 a4 x1 y1 (F.inv (K.add y1 y1))) (F.inv (K.add x1 (K.neg (AssocDbl2.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))))) x1 (AssocDbl2.xS K a2 a4 x1 (F.inv (K.add y1 y1)))) (ySum K a2 x1 y1 (AssocDbl2.xS K a2 a4 x1 (F.inv (K.add y1 y1))) (AssocDbl2.yS K a2 a4 x1 y1 (F.inv (K.add y1 y1))) (F.inv (K.add x1 (K.neg (AssocDbl2.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))) := by
    rw [hD]
    exact AssocGP.sum_chord K F a2 a4 x1 y1 (AssocDbl2.xS K a2 a4 x1 (F.inv (K.add y1 y1))) (AssocDbl2.yS K a2 a4 x1 y1 (F.inv (K.add y1 y1))) hx
  have oT := on_add K F a2 a4 a6 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)) hP oD
  cases hx2 : F.isz (K.add x1 (K.neg (x3 K (pp K a2 (slope K y1 (AssocDbl2.yS K a2 a4 x1 y1 (F.inv (K.add y1 y1))) (F.inv (K.add x1 (K.neg (AssocDbl2.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))))) x1 (AssocDbl2.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) with
  | true =>
    have ex := eq_of_isz K F x1 (x3 K (pp K a2 (slope K y1 (AssocDbl2.yS K a2 a4 x1 y1 (F.inv (K.add y1 y1))) (F.inv (K.add x1 (K.neg (AssocDbl2.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))))) x1 (AssocDbl2.xS K a2 a4 x1 (F.inv (K.add y1 y1)))) hx2
    cases ChordGroupTan.same_pt K F a2 a4 a6 (padd K F a2 a4 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1))) (Pt.A x1 y1) (x3 K (pp K a2 (slope K y1 (AssocDbl2.yS K a2 a4 x1 y1 (F.inv (K.add y1 y1))) (F.inv (K.add x1 (K.neg (AssocDbl2.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))))) x1 (AssocDbl2.xS K a2 a4 x1 (F.inv (K.add y1 y1)))) (ySum K a2 x1 y1 (AssocDbl2.xS K a2 a4 x1 (F.inv (K.add y1 y1))) (AssocDbl2.yS K a2 a4 x1 y1 (F.inv (K.add y1 y1))) (F.inv (K.add x1 (K.neg (AssocDbl2.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))) x1 y1 hT rfl ex.symm oT hP with
    | inl k =>
      have c := ChordGroupTanA.c_T_P K F a2 a4 a6 hns (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)) hP oD k
      rw [hD] at c
      exact False.elim (ChordGroupTan.a_ne_o _ _ c)
    | inr k =>
      have kk := ChordGroupTanA.r_from_T K F a2 a4 a6 hns (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)) hP oD
      rw [k, ← pneg_add K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)] at kk
      have z := add_neg K F a2 a4 (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1))
      rw [← kk] at z
      rw [z, k, add_neg K F a2 a4 (Pt.A x1 y1)]
  | false =>
  cases hy2 : F.isz (K.add (AssocDbl2.yS K a2 a4 x1 y1 (F.inv (K.add y1 y1))) (AssocDbl2.yS K a2 a4 x1 y1 (F.inv (K.add y1 y1)))) with
  | true =>
    have hz2 : K.add (AssocDbl2.yS K a2 a4 x1 y1 (F.inv (K.add y1 y1))) (AssocDbl2.yS K a2 a4 x1 y1 (F.inv (K.add y1 y1))) = K.zero := F.hz _ hy2
    have nD : pneg K (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)) = (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)) := by
      rw [hD]
      exact ChordTwoTors.neg_self K (AssocDbl2.xS K a2 a4 x1 (F.inv (K.add y1 y1))) (AssocDbl2.yS K a2 a4 x1 y1 (F.inv (K.add y1 y1))) hz2
    have l : padd K F a2 a4 (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)) (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)) = Pt.O := by
      rw [hD]
      exact ChordTwoTors.dbl_zero K F a2 a4 (AssocDbl2.xS K a2 a4 x1 (F.inv (K.add y1 y1))) (AssocDbl2.yS K a2 a4 x1 y1 (F.inv (K.add y1 y1))) hz2
    have r : padd K F a2 a4 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (pneg K (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)))) = Pt.O := by
      rw [ChordGroupTanS.neg3 K F a2 a4 a6 hns (Pt.A x1 y1) hP (Pt.A x1 y1) hP, add_neg K F a2 a4 (Pt.A x1 y1)]
    rw [nD] at r
    rw [l, r]
  | false =>
  rw [hD, ChordGroupTanG.sum_tan K F a2 a4 (AssocDbl2.xS K a2 a4 x1 (F.inv (K.add y1 y1))) (AssocDbl2.yS K a2 a4 x1 y1 (F.inv (K.add y1 y1))) hy2, AssocGP.sum_chord K F a2 a4 x1 y1 (AssocDbl2.xS K a2 a4 x1 (F.inv (K.add y1 y1))) (AssocDbl2.yS K a2 a4 x1 y1 (F.inv (K.add y1 y1))) hx]
  unfold chordP
  rw [AssocGP.sum_chord K F a2 a4 x1 y1 (x3 K (pp K a2 (slope K y1 (AssocDbl2.yS K a2 a4 x1 y1 (F.inv (K.add y1 y1))) (F.inv (K.add x1 (K.neg (AssocDbl2.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))))) x1 (AssocDbl2.xS K a2 a4 x1 (F.inv (K.add y1 y1)))) (ySum K a2 x1 y1 (AssocDbl2.xS K a2 a4 x1 (F.inv (K.add y1 y1))) (AssocDbl2.yS K a2 a4 x1 y1 (F.inv (K.add y1 y1))) (F.inv (K.add x1 (K.neg (AssocDbl2.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))) hx2]
  unfold tanP chordP
  exact CancelSame.ptA_eq' _ _ _ _
    (AssocDbl2.x_two_two K x1 y1 a2 a4 a6 (F.inv (K.add y1 y1)) (F.inv (K.add (AssocDbl2.yS K a2 a4 x1 y1 (F.inv (K.add y1 y1))) (AssocDbl2.yS K a2 a4 x1 y1 (F.inv (K.add y1 y1))))) (F.inv (K.add x1 (K.neg (AssocDbl2.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add x1 (K.neg (x3 K (pp K a2 (slope K y1 (AssocDbl2.yS K a2 a4 x1 y1 (F.inv (K.add y1 y1))) (F.inv (K.add x1 (K.neg (AssocDbl2.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))))) x1 (AssocDbl2.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))) hP (F.hi _ hy) (F.hi _ hy2) (F.hi _ hx) (F.hi _ hx2))
    (AssocDbl2.y_two_two K x1 y1 a2 a4 (F.inv (K.add y1 y1)) (F.inv (K.add (AssocDbl2.yS K a2 a4 x1 y1 (F.inv (K.add y1 y1))) (AssocDbl2.yS K a2 a4 x1 y1 (F.inv (K.add y1 y1))))) (F.inv (K.add x1 (K.neg (AssocDbl2.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add x1 (K.neg (x3 K (pp K a2 (slope K y1 (AssocDbl2.yS K a2 a4 x1 y1 (F.inv (K.add y1 y1))) (F.inv (K.add x1 (K.neg (AssocDbl2.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))))) x1 (AssocDbl2.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))) (F.hi _ hy) (F.hi _ hy2) (F.hi _ hx) (F.hi _ hx2))

end

end ChordGroupD2

#print axioms ChordGroupD2.d2
