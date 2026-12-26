/-
  lang/ChordGroupD3 — LGL Shimura step, piece E10 (toward assoc_all: the position R = 3P of the tangent case, for the
  group law lang/ChordGroup). On a curve nonsingular at its points of order 2 (lang/CancelFull), for every point P,
  with 3P = P + 2P,
      (P + P) + 3P = P + (P + 3P)                                                                    (d3)
  P = O and P of order 2 directly; the coincidences 2P = ±P, 3P = ±P, 3P = ±2P, P + 3P = ±P, P + 3P = ±2P and
  2P + 3P = ±P are reduced by cancellation (each is impossible or forces a small order); otherwise lang/AssocDbl3
  (x_three, y_three).
    px, d3
  Lean 4 core plus lang/AssocDbl3, lang/ChordGroupTan; proofs by case analysis and rewriting, no axioms.
-/
import lang.AssocDbl3
import lang.ChordGroupTan

namespace ChordGroupD3

open DetChain LibRing ChordThird ChordPoint ChordRat TangentThird TangentPoint ChordGroup ChordGroupNeg AssocNeg

section
variable {R : Type} (K : CRing R)

/-- the x-coordinate of an affine point (z at O). -/
def px (Q : Pt R) (z : R) : R :=
  match Q with
  | Pt.O => z
  | Pt.A x _ => x

/-- **(P + P) + (P + (P + P)) = P + (P + (P + (P + P))).** -/
theorem d3 (F : FD K) (a2 a4 a6 : R)
    (hns : ∀ x y : R, K.mul y y = gc K a2 a4 a6 x → F.isz (K.add y y) = true → F.isz (dg K a2 a4 x) = false)
    (P : Pt R) (hP : OnC K a2 a4 a6 P) :
    padd K F a2 a4 (padd K F a2 a4 P P) (padd K F a2 a4 P (padd K F a2 a4 P P))
      = padd K F a2 a4 P (padd K F a2 a4 P (padd K F a2 a4 P (padd K F a2 a4 P P))) := by
  cases P with
  | O => rfl
  | A x1 y1 =>
  cases hy : F.isz (K.add y1 y1) with
  | true =>
    have hz : K.add y1 y1 = K.zero := F.hz _ hy
    rw [ChordTwoTors.dbl_zero K F a2 a4 x1 y1 hz, add_O_r K F a2 a4 (Pt.A x1 y1), add_O_l K F a2 a4 (Pt.A x1 y1),
      ChordTwoTors.dbl_zero K F a2 a4 x1 y1 hz, add_O_r K F a2 a4 (Pt.A x1 y1)]
  | false =>
  have hD : (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)) = Pt.A (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))) (AssocDbl3.yS K a2 a4 x1 y1 (F.inv (K.add y1 y1))) := ChordGroupTanG.sum_tan K F a2 a4 x1 y1 hy
  have oD := on_add K F a2 a4 a6 (Pt.A x1 y1) (Pt.A x1 y1) hP hP
  have oT := on_add K F a2 a4 a6 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)) hP oD
  have onP := on_neg K a2 a4 a6 (Pt.A x1 y1) hP
  cases hd : F.isz (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))) with
  | true =>
    have ex := eq_of_isz K F x1 (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))) hd
    cases ChordGroupTan.same_pt K F a2 a4 a6 (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)) (Pt.A x1 y1) (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))) (AssocDbl3.yS K a2 a4 x1 y1 (F.inv (K.add y1 y1))) x1 y1 hD rfl ex.symm oD hP with
    | inl k =>
      have c := CancelFull.cancel_full K F a2 a4 a6 hns (Pt.A x1 y1) (Pt.A x1 y1) hP hP
      rw [k, add_neg K F a2 a4 (Pt.A x1 y1)] at c
      exact False.elim (ChordGroupTan.a_ne_o x1 y1 c.symm)
    | inr k =>
      rw [k, add_neg K F a2 a4 (Pt.A x1 y1), add_O_r K F a2 a4 (pneg K (Pt.A x1 y1)), add_O_r K F a2 a4 (Pt.A x1 y1), k]
  | false =>
  have hT : (padd K F a2 a4 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1))) = Pt.A (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))) (AssocDbl3.yT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))) := by
    rw [hD]
    exact AssocGP.sum_chord K F a2 a4 x1 y1 (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))) (AssocDbl3.yS K a2 a4 x1 y1 (F.inv (K.add y1 y1))) hd
  cases hdF : F.isz (K.add x1 (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))))) with
  | true =>
    have ex := eq_of_isz K F x1 (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))) hdF
    cases ChordGroupTan.same_pt K F a2 a4 a6 (padd K F a2 a4 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1))) (Pt.A x1 y1) (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))) (AssocDbl3.yT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))) x1 y1 hT rfl ex.symm oT hP with
    | inl k =>
      have c := ChordGroupTanA.c_T_P K F a2 a4 a6 hns (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)) hP oD k
      rw [hD] at c
      exact False.elim (ChordGroupTan.a_ne_o _ _ c)
    | inr k =>
      rw [k, add_neg K F a2 a4 (Pt.A x1 y1), add_O_r K F a2 a4 (Pt.A x1 y1)]
      exact CancelFull.cancel_full K F a2 a4 a6 hns (Pt.A x1 y1) (Pt.A x1 y1) hP hP
  | false =>
  have hF : (padd K F a2 a4 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)))) = Pt.A (AssocDbl3.xF K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))))))) (AssocDbl3.yF K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))))))) := by
    rw [hT]
    exact AssocGP.sum_chord K F a2 a4 x1 y1 (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))) (AssocDbl3.yT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))) hdF
  have oF := on_add K F a2 a4 a6 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1))) hP oT
  cases hdA : F.isz (K.add (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))) (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))))) with
  | true =>
    have ex := eq_of_isz K F (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))) (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))) hdA
    cases ChordGroupTan.same_pt K F a2 a4 a6 (padd K F a2 a4 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1))) (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)) (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))) (AssocDbl3.yT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))) (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))) (AssocDbl3.yS K a2 a4 x1 y1 (F.inv (K.add y1 y1))) hT hD ex.symm oT oD with
    | inl k =>
      have c := CancelFull.cancel_full K F a2 a4 a6 hns (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)) hP oD
      rw [k, add_neg K F a2 a4 (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1))] at c
      exact False.elim (ChordGroupTan.a_ne_o x1 y1 c.symm)
    | inr k =>
      rw [k, add_neg K F a2 a4 (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)), ChordGroupTanS.neg3 K F a2 a4 a6 hns (Pt.A x1 y1) hP (Pt.A x1 y1) hP, add_neg K F a2 a4 (Pt.A x1 y1)]
  | false =>
  cases hdB : F.isz (K.add x1 (K.neg (AssocDbl3.xF K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))))))))) with
  | true =>
    have ex := eq_of_isz K F x1 (AssocDbl3.xF K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))))))) hdB
    cases ChordGroupTan.same_pt K F a2 a4 a6 (padd K F a2 a4 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)))) (Pt.A x1 y1) (AssocDbl3.xF K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))))))) (AssocDbl3.yF K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))))))) x1 y1 hF rfl ex.symm oF hP with
    | inl k =>
      have c := ChordGroupTanA.c_T_P K F a2 a4 a6 hns (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1))) hP oT k
      rw [hT] at c
      exact False.elim (ChordGroupTan.a_ne_o _ _ c)
    | inr k =>
      have kT := ChordGroupTanA.r_from_T K F a2 a4 a6 hns (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1))) hP oT
      rw [k, ← pneg_add K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)] at kT
      rw [kT, add_neg K F a2 a4 (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)), ChordGroupTanS.neg3 K F a2 a4 a6 hns (Pt.A x1 y1) hP (Pt.A x1 y1) hP, add_neg K F a2 a4 (Pt.A x1 y1)]
  | false =>
  have hL : (padd K F a2 a4 (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)) (padd K F a2 a4 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)))) = Pt.A (AssocDbl3.xA K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))) (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))))))) (AssocDbl3.yA K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))) (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))))))) := by
    rw [hT, hD]
    exact AssocGP.sum_chord K F a2 a4 (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))) (AssocDbl3.yS K a2 a4 x1 y1 (F.inv (K.add y1 y1))) (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))) (AssocDbl3.yT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))) hdA
  have hR : (padd K F a2 a4 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1))))) = Pt.A (AssocDbl3.xB K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xF K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))))))))))) (AssocDbl3.yB K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xF K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))))))))))) := by
    rw [hF]
    exact AssocGP.sum_chord K F a2 a4 x1 y1 (AssocDbl3.xF K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))))))) (AssocDbl3.yF K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))))))) hdB
  have oA := on_add K F a2 a4 a6 (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)) (padd K F a2 a4 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1))) oD oT
  have oB := on_add K F a2 a4 a6 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)))) hP oF
  have hx3 : (AssocDbl3.xA K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))) (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))))))) = (AssocDbl3.xB K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xF K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))))))))))) := AssocDbl3.x_three K x1 y1 a2 a4 a6 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))) (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xF K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))))))))))) hP (F.hi _ hy) (F.hi _ hd)
    (F.hi _ hdA) (F.hi _ hdF) (F.hi _ hdB)
  cases hdAP : F.isz (K.add (AssocDbl3.xA K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))) (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))))))) (K.neg x1)) with
  | true =>
    have ex := eq_of_isz K F (AssocDbl3.xA K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))) (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))))))) x1 hdAP
    have exB : (AssocDbl3.xB K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xF K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))))))))))) = x1 := by
      rw [← hx3]
      exact ex
    cases ChordGroupTan.same_pt K F a2 a4 a6 (padd K F a2 a4 (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)) (padd K F a2 a4 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)))) (Pt.A x1 y1) (AssocDbl3.xA K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))) (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))))))) (AssocDbl3.yA K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))) (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))))))) x1 y1 hL rfl ex oA hP with
    | inl kA =>
      cases ChordGroupTan.same_pt K F a2 a4 a6 (padd K F a2 a4 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1))))) (Pt.A x1 y1) (AssocDbl3.xB K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xF K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))))))))))) (AssocDbl3.yB K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xF K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))))))))))) x1 y1 hR rfl exB oB hP with
      | inl kB => rw [kA, kB]
      | inr kB =>
        have kF := ChordGroupTanA.r_from_T K F a2 a4 a6 hns (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)))) hP oF
        rw [kB, ← pneg_add K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)] at kF
        have kT := ChordGroupTanA.r_from_T K F a2 a4 a6 hns (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1))) hP oT
        rw [kF, ← pneg_add K F a2 a4 (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)) (Pt.A x1 y1), add_comm K F a2 a4 a6 (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)) (Pt.A x1 y1) oD hP] at kT
        have c := CancelFull.cancel_full K F a2 a4 a6 hns (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)) (padd K F a2 a4 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1))) oD oT
        rw [kA, ← kT, kF] at c
        rw [c] at kF
        have kT2 := ChordGroupTanA.r_from_T K F a2 a4 a6 hns (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1))) hP oT
        rw [kF, CancelFull.cancel_full K F a2 a4 a6 hns (Pt.A x1 y1) (Pt.A x1 y1) hP hP] at kT2
        have c2 := ChordGroupTanA.c_T_P K F a2 a4 a6 hns (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)) hP oD kT2
        rw [hD] at c2
        exact False.elim (ChordGroupTan.a_ne_o _ _ c2)
    | inr kA =>
      cases ChordGroupTan.same_pt K F a2 a4 a6 (padd K F a2 a4 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1))))) (Pt.A x1 y1) (AssocDbl3.xB K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xF K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))))))))))) (AssocDbl3.yB K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xF K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))))))))))) x1 y1 hR rfl exB oB hP with
      | inl kB =>
        have c := ChordGroupTanA.c_T_P K F a2 a4 a6 hns (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)))) hP oF kB
        rw [hF] at c
        exact False.elim (ChordGroupTan.a_ne_o _ _ c)
      | inr kB => rw [kA, kB]
  | false =>
  cases hdSF : F.isz (K.add (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))) (K.neg (AssocDbl3.xF K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))))))))) with
  | true =>
    have ex := eq_of_isz K F (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))) (AssocDbl3.xF K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))))))) hdSF
    cases ChordGroupTan.same_pt K F a2 a4 a6 (padd K F a2 a4 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)))) (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)) (AssocDbl3.xF K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))))))) (AssocDbl3.yF K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))))))) (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))) (AssocDbl3.yS K a2 a4 x1 y1 (F.inv (K.add y1 y1))) hF hD ex.symm oF oD with
    | inl k =>
      have kT := ChordGroupTanA.r_from_T K F a2 a4 a6 hns (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1))) hP oT
      rw [k, CancelFull.cancel_full K F a2 a4 a6 hns (Pt.A x1 y1) (Pt.A x1 y1) hP hP] at kT
      have c := ChordGroupTanA.c_T_P K F a2 a4 a6 hns (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)) hP oD kT
      rw [hD] at c
      exact False.elim (ChordGroupTan.a_ne_o _ _ c)
    | inr k =>
      have kB : (padd K F a2 a4 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1))))) = (pneg K (Pt.A x1 y1)) := by
        rw [k]
        exact ChordGroupTanS.neg3 K F a2 a4 a6 hns (Pt.A x1 y1) hP (Pt.A x1 y1) hP
      rw [hR] at kB
      have exB : (AssocDbl3.xB K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xF K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))))))))))) = x1 := congrArg (fun Q => px Q x1) kB
      have z : F.isz (K.add (AssocDbl3.xA K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))) (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))))))) (K.neg x1)) = true := by
        rw [hx3, exB]
        exact isz_of_zero K F (K.add x1 (K.neg x1)) (by lib_ring)
      rw [hdAP] at z
      exact Bool.noConfusion z
  | false =>
  have hdPB : F.isz (K.add x1 (K.neg (AssocDbl3.xB K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xF K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))))))))))))) = false := by
    have e1 : K.add x1 (K.neg (AssocDbl3.xB K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xF K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))))))))))))) = K.neg (K.add (AssocDbl3.xA K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))) (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))))))) (K.neg x1)) := by
      rw [← hx3]
      lib_ring
    rw [e1, isz_neg K F]
    exact hdAP
  have hy3 := AssocDbl3.y_three K x1 y1 a2 a4 a6 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))) (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xF K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))))))))))) hP (F.hi _ hy) (F.hi _ hd)
    (F.hi _ hdA) (F.hi _ hdF) (F.hi _ hdB) (F.inv (K.add (AssocDbl3.xA K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))) (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))))))))))) (K.neg x1))) (F.inv (K.add (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1))) (K.neg (AssocDbl3.xF K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))))))))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xB K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xF K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))) (F.inv (K.add x1 (K.neg (AssocDbl3.xT K a2 a4 x1 y1 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg (AssocDbl3.xS K a2 a4 x1 (F.inv (K.add y1 y1)))))))))))))))))) (F.hi _ hdAP) (F.hi _ hdSF) (F.hi _ hdPB)
  rw [hL, hR]
  exact CancelSame.ptA_eq' _ _ _ _ hx3 hy3

end

end ChordGroupD3

#print axioms ChordGroupD3.px
#print axioms ChordGroupD3.d3
