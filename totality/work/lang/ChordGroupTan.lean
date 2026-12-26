/-
  lang/ChordGroupTan — LGL Shimura step, piece E10 (toward assoc_all: the tangent case for every third point). On a
  curve nonsingular at its points of order 2 (lang/CancelFull), for all points P, R of the curve,
      (P + P) + R = P + (P + R)                                                                      (assoc_tan)
  provided it holds at the two positions R = 2P and R = 3P (hypotheses hD2, hD3; discharged by lang/AssocDbl2 and
  lang/AssocDbl3 through their bridges). Case split: P = O; P of order 2 (lang/ChordGroupTanS.tan_two_tors); R = O;
  then each x-coincidence blocking the general position (lang/ChordGroupTanG.tan_gen) gives two points with the same
  x, hence equal or opposite (same_pt, from lang/AssocSign.sign_or), and lang/ChordGroupTanA sends the case to
  R = ±P, −2P, −3P (lang/ChordGroupTanS), to R = 2P, 3P (hD2, hD3), or to a contradiction (an affine point is O).
    a_ne_o, same_pt, assoc_tan
  Lean 4 core plus lang/ChordGroupTanA, lang/ChordGroupTanG, lang/AssocSign, lang/ChordTwoTors; proofs by case
  analysis and rewriting, no axioms.
-/
import lang.ChordGroupTanA
import lang.ChordGroupTanG
import lang.AssocSign
import lang.ChordTwoTors

namespace ChordGroupTan

open DetChain LibRing ChordThird ChordPoint ChordRat TangentThird TangentPoint ChordGroup ChordGroupNeg AssocNeg

section
variable {R : Type} (K : CRing R)

/-- an affine point is not the point at infinity. -/
theorem a_ne_o (x y : R) (h : (Pt.A x y : Pt R) = Pt.O) : False := by
  cases h

/-- two affine points of the curve with the same x are equal or opposite. -/
theorem same_pt (F : FD K) (a2 a4 a6 : R) (A B : Pt R) (xa ya xb yb : R) (hA : A = Pt.A xa ya) (hB : B = Pt.A xb yb)
    (hx : xa = xb) (oA : OnC K a2 a4 a6 A) (oB : OnC K a2 a4 a6 B) : A = B ∨ A = pneg K B := by
  rw [hA] at oA ⊢
  rw [hB] at oB ⊢
  have oA' : K.mul ya ya = gc K a2 a4 a6 xb := by
    rw [← hx]
    exact oA
  have oB' : K.mul yb yb = gc K a2 a4 a6 xb := oB
  cases AssocSign.sign_or K F a2 a4 a6 xb ya yb oA' oB' with
  | inl h =>
    left
    rw [hx, h]
  | inr h =>
    right
    show Pt.A xa ya = Pt.A xb (K.neg yb)
    rw [hx, h]

/-- **(P + P) + R = P + (P + R)** for all points, given the positions R = 2P, 3P. -/
theorem assoc_tan (F : FD K) (a2 a4 a6 : R)
    (hns : ∀ x y : R, K.mul y y = gc K a2 a4 a6 x → F.isz (K.add y y) = true → F.isz (dg K a2 a4 x) = false)
    (P R0 : Pt R) (hP : OnC K a2 a4 a6 P) (hR : OnC K a2 a4 a6 R0)
    (hD2 : padd K F a2 a4 (padd K F a2 a4 P P) (padd K F a2 a4 P P)
      = padd K F a2 a4 P (padd K F a2 a4 P (padd K F a2 a4 P P)))
    (hD3 : padd K F a2 a4 (padd K F a2 a4 P P) (padd K F a2 a4 P (padd K F a2 a4 P P))
      = padd K F a2 a4 P (padd K F a2 a4 P (padd K F a2 a4 P (padd K F a2 a4 P P)))) :
    padd K F a2 a4 (padd K F a2 a4 P P) R0 = padd K F a2 a4 P (padd K F a2 a4 P R0) := by
  cases P with
  | O => rfl
  | A x1 y1 =>
  cases hy : F.isz (K.add y1 y1) with
  | true =>
    have hz : K.add y1 y1 = K.zero := F.hz _ hy
    exact ChordGroupTanS.tan_two_tors K F a2 a4 a6 hns (Pt.A x1 y1) hP R0 hR (ChordTwoTors.dbl_zero K F a2 a4 x1 y1 hz)
      (ChordTwoTors.neg_self K x1 y1 hz)
  | false =>
  cases R0 with
  | O => exact ChordGroupTanS.tan_O K F a2 a4 (Pt.A x1 y1)
  | A xc yc =>
  have hD : (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)) = Pt.A (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1) (K.neg (K.add (K.mul (tslope K a2 a4 x1 (F.inv (K.add y1 y1))) (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1)) (cs K x1 y1 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))))) := ChordGroupTanG.sum_tan K F a2 a4 x1 y1 hy
  have oD := on_add K F a2 a4 a6 (Pt.A x1 y1) (Pt.A x1 y1) hP hP
  have oT := on_add K F a2 a4 a6 (Pt.A x1 y1) (Pt.A xc yc) hP hR
  cases h13 : F.isz (K.add x1 (K.neg xc)) with
  | true =>
    have ex := eq_of_isz K F x1 xc h13
    cases same_pt K F a2 a4 a6 (Pt.A xc yc) (Pt.A x1 y1) xc yc x1 y1 rfl rfl ex.symm hR hP with
    | inl k =>
      rw [k]
      exact ChordGroupTanS.tan_P K F a2 a4 a6 (Pt.A x1 y1) hP
    | inr k =>
      rw [k]
      exact ChordGroupTanS.tan_negP K F a2 a4 a6 hns (Pt.A x1 y1) hP
  | false =>
  have hT : (padd K F a2 a4 (Pt.A x1 y1) (Pt.A xc yc)) = Pt.A (x3 K (pp K a2 (slope K y1 yc (F.inv (K.add x1 (K.neg xc))))) x1 xc) (ySum K a2 x1 y1 xc yc (F.inv (K.add x1 (K.neg xc)))) := AssocGP.sum_chord K F a2 a4 x1 y1 xc yc h13
  cases hS3 : F.isz (K.add (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1) (K.neg xc)) with
  | true =>
    have ex := eq_of_isz K F (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1) xc hS3
    cases same_pt K F a2 a4 a6 (Pt.A xc yc) (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)) xc yc (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1) (K.neg (K.add (K.mul (tslope K a2 a4 x1 (F.inv (K.add y1 y1))) (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1)) (cs K x1 y1 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))))) rfl hD ex.symm hR oD with
    | inl k =>
      rw [k]
      exact hD2
    | inr k =>
      rw [k]
      exact ChordGroupTanS.tan_neg2P K F a2 a4 a6 hns (Pt.A x1 y1) hP
  | false =>
  have hDR : (padd K F a2 a4 (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)) (Pt.A xc yc)) = Pt.A (x3 K (pp K a2 (slope K (K.neg (K.add (K.mul (tslope K a2 a4 x1 (F.inv (K.add y1 y1))) (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1)) (cs K x1 y1 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))))) yc (F.inv (K.add (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1) (K.neg xc))))) (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1) xc) (ySum K a2 (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1) (K.neg (K.add (K.mul (tslope K a2 a4 x1 (F.inv (K.add y1 y1))) (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1)) (cs K x1 y1 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))))) xc yc (F.inv (K.add (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1) (K.neg xc)))) := by
    rw [hD]
    exact AssocGP.sum_chord K F a2 a4 (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1) (K.neg (K.add (K.mul (tslope K a2 a4 x1 (F.inv (K.add y1 y1))) (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1)) (cs K x1 y1 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))))) xc yc hS3
  cases h1T : F.isz (K.add x1 (K.neg (x3 K (pp K a2 (slope K y1 yc (F.inv (K.add x1 (K.neg xc))))) x1 xc))) with
  | true =>
    have ex := eq_of_isz K F x1 (x3 K (pp K a2 (slope K y1 yc (F.inv (K.add x1 (K.neg xc))))) x1 xc) h1T
    cases same_pt K F a2 a4 a6 (padd K F a2 a4 (Pt.A x1 y1) (Pt.A xc yc)) (Pt.A x1 y1) (x3 K (pp K a2 (slope K y1 yc (F.inv (K.add x1 (K.neg xc))))) x1 xc) (ySum K a2 x1 y1 xc yc (F.inv (K.add x1 (K.neg xc)))) x1 y1 hT rfl ex.symm oT hP with
    | inl k => exact False.elim (a_ne_o xc yc (ChordGroupTanA.c_T_P K F a2 a4 a6 hns (Pt.A x1 y1) (Pt.A xc yc) hP hR k))
    | inr k => exact ChordGroupTanA.c_T_negP K F a2 a4 a6 hns (Pt.A x1 y1) (Pt.A xc yc) hP hR k
  | false =>
  have hPT : (padd K F a2 a4 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (Pt.A xc yc))) = Pt.A (x3 K (pp K a2 (slope K y1 (ySum K a2 x1 y1 xc yc (F.inv (K.add x1 (K.neg xc)))) (F.inv (K.add x1 (K.neg (x3 K (pp K a2 (slope K y1 yc (F.inv (K.add x1 (K.neg xc))))) x1 xc)))))) x1 (x3 K (pp K a2 (slope K y1 yc (F.inv (K.add x1 (K.neg xc))))) x1 xc)) (ySum K a2 x1 y1 (x3 K (pp K a2 (slope K y1 yc (F.inv (K.add x1 (K.neg xc))))) x1 xc) (ySum K a2 x1 y1 xc yc (F.inv (K.add x1 (K.neg xc)))) (F.inv (K.add x1 (K.neg (x3 K (pp K a2 (slope K y1 yc (F.inv (K.add x1 (K.neg xc))))) x1 xc))))) := by
    rw [hT]
    exact AssocGP.sum_chord K F a2 a4 x1 y1 (x3 K (pp K a2 (slope K y1 yc (F.inv (K.add x1 (K.neg xc))))) x1 xc) (ySum K a2 x1 y1 xc yc (F.inv (K.add x1 (K.neg xc)))) h1T
  cases hf1 : F.isz (K.add (x3 K (pp K a2 (slope K (K.neg (K.add (K.mul (tslope K a2 a4 x1 (F.inv (K.add y1 y1))) (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1)) (cs K x1 y1 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))))) yc (F.inv (K.add (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1) (K.neg xc))))) (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1) xc) (K.neg x1)) with
  | true =>
    have ex := eq_of_isz K F (x3 K (pp K a2 (slope K (K.neg (K.add (K.mul (tslope K a2 a4 x1 (F.inv (K.add y1 y1))) (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1)) (cs K x1 y1 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))))) yc (F.inv (K.add (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1) (K.neg xc))))) (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1) xc) x1 hf1
    cases same_pt K F a2 a4 a6 (padd K F a2 a4 (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)) (Pt.A xc yc)) (Pt.A x1 y1) (x3 K (pp K a2 (slope K (K.neg (K.add (K.mul (tslope K a2 a4 x1 (F.inv (K.add y1 y1))) (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1)) (cs K x1 y1 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))))) yc (F.inv (K.add (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1) (K.neg xc))))) (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1) xc) (ySum K a2 (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1) (K.neg (K.add (K.mul (tslope K a2 a4 x1 (F.inv (K.add y1 y1))) (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1)) (cs K x1 y1 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))))) xc yc (F.inv (K.add (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1) (K.neg xc)))) x1 y1 hDR rfl ex (on_add K F a2 a4 a6 (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)) (Pt.A xc yc) oD hR) hP with
    | inl k => exact ChordGroupTanA.c_DR_P K F a2 a4 a6 hns (Pt.A x1 y1) (Pt.A xc yc) hP hR k
    | inr k => exact ChordGroupTanA.c_DR_negP K F a2 a4 a6 hns (Pt.A x1 y1) (Pt.A xc yc) hP hR k
  | false =>
  cases hf2 : F.isz (K.add (x3 K (pp K a2 (slope K y1 (ySum K a2 x1 y1 xc yc (F.inv (K.add x1 (K.neg xc)))) (F.inv (K.add x1 (K.neg (x3 K (pp K a2 (slope K y1 yc (F.inv (K.add x1 (K.neg xc))))) x1 xc)))))) x1 (x3 K (pp K a2 (slope K y1 yc (F.inv (K.add x1 (K.neg xc))))) x1 xc)) (K.neg x1)) with
  | true =>
    have ex := eq_of_isz K F (x3 K (pp K a2 (slope K y1 (ySum K a2 x1 y1 xc yc (F.inv (K.add x1 (K.neg xc)))) (F.inv (K.add x1 (K.neg (x3 K (pp K a2 (slope K y1 yc (F.inv (K.add x1 (K.neg xc))))) x1 xc)))))) x1 (x3 K (pp K a2 (slope K y1 yc (F.inv (K.add x1 (K.neg xc))))) x1 xc)) x1 hf2
    cases same_pt K F a2 a4 a6 (padd K F a2 a4 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (Pt.A xc yc))) (Pt.A x1 y1) (x3 K (pp K a2 (slope K y1 (ySum K a2 x1 y1 xc yc (F.inv (K.add x1 (K.neg xc)))) (F.inv (K.add x1 (K.neg (x3 K (pp K a2 (slope K y1 yc (F.inv (K.add x1 (K.neg xc))))) x1 xc)))))) x1 (x3 K (pp K a2 (slope K y1 yc (F.inv (K.add x1 (K.neg xc))))) x1 xc)) (ySum K a2 x1 y1 (x3 K (pp K a2 (slope K y1 yc (F.inv (K.add x1 (K.neg xc))))) x1 xc) (ySum K a2 x1 y1 xc yc (F.inv (K.add x1 (K.neg xc)))) (F.inv (K.add x1 (K.neg (x3 K (pp K a2 (slope K y1 yc (F.inv (K.add x1 (K.neg xc))))) x1 xc))))) x1 y1 hPT rfl ex (on_add K F a2 a4 a6 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (Pt.A xc yc)) hP oT) hP with
    | inl k =>
      have k2 := ChordGroupTanA.c_PT_P K F a2 a4 a6 hns (Pt.A x1 y1) (Pt.A xc yc) hP hR k
      rw [hT] at k2
      exact False.elim (a_ne_o _ _ k2)
    | inr k => exact ChordGroupTanA.c_PT_negP K F a2 a4 a6 hns (Pt.A x1 y1) (Pt.A xc yc) hP hR k
  | false =>
  have h31 : F.isz (K.add xc (K.neg x1)) = false := by
    have e : K.add xc (K.neg x1) = K.neg (K.add x1 (K.neg xc)) := by lib_ring
    rw [e, isz_neg K F]
    exact h13
  have hQ : (padd K F a2 a4 (Pt.A xc yc) (pneg K (Pt.A x1 y1))) = Pt.A (x3 K (pp K a2 (slope K yc (K.neg y1) (F.inv (K.add xc (K.neg x1))))) xc x1) (ySum K a2 xc yc x1 (K.neg y1) (F.inv (K.add xc (K.neg x1)))) := AssocGP.sum_chord K F a2 a4 xc yc x1 (K.neg y1) h31
  have oQ := on_add K F a2 a4 a6 (Pt.A xc yc) (pneg K (Pt.A x1 y1)) hR (on_neg K a2 a4 a6 (Pt.A x1 y1) hP)
  cases hk : F.isz (K.add (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1) (K.neg (x3 K (pp K a2 (slope K yc (K.neg y1) (F.inv (K.add xc (K.neg x1))))) xc x1))) with
  | true =>
    have ex := eq_of_isz K F (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1) (x3 K (pp K a2 (slope K yc (K.neg y1) (F.inv (K.add xc (K.neg x1))))) xc x1) hk
    cases same_pt K F a2 a4 a6 (padd K F a2 a4 (Pt.A xc yc) (pneg K (Pt.A x1 y1))) (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)) (x3 K (pp K a2 (slope K yc (K.neg y1) (F.inv (K.add xc (K.neg x1))))) xc x1) (ySum K a2 xc yc x1 (K.neg y1) (F.inv (K.add xc (K.neg x1)))) (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1) (K.neg (K.add (K.mul (tslope K a2 a4 x1 (F.inv (K.add y1 y1))) (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1)) (cs K x1 y1 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))))) hQ hD ex.symm oQ oD with
    | inl k => exact ChordGroupTanA.c_Q_D K F a2 a4 a6 hns (Pt.A x1 y1) (Pt.A xc yc) hP hR hD3 k
    | inr k => exact ChordGroupTanA.c_Q_negD K F a2 a4 a6 hns (Pt.A x1 y1) (Pt.A xc yc) hP hR k
  | false =>
  cases hq : F.isz (K.add x1 (K.neg (x3 K (pp K a2 (slope K yc (K.neg y1) (F.inv (K.add xc (K.neg x1))))) xc x1))) with
  | true =>
    have ex := eq_of_isz K F x1 (x3 K (pp K a2 (slope K yc (K.neg y1) (F.inv (K.add xc (K.neg x1))))) xc x1) hq
    cases same_pt K F a2 a4 a6 (padd K F a2 a4 (Pt.A xc yc) (pneg K (Pt.A x1 y1))) (Pt.A x1 y1) (x3 K (pp K a2 (slope K yc (K.neg y1) (F.inv (K.add xc (K.neg x1))))) xc x1) (ySum K a2 xc yc x1 (K.neg y1) (F.inv (K.add xc (K.neg x1)))) x1 y1 hQ rfl ex.symm oQ hP with
    | inl k => exact ChordGroupTanA.c_Q_P K F a2 a4 a6 hns (Pt.A x1 y1) (Pt.A xc yc) hP hR hD2 k
    | inr k => exact False.elim (a_ne_o xc yc (ChordGroupTanA.c_Q_negP K F a2 a4 a6 hns (Pt.A x1 y1) (Pt.A xc yc) hP hR k))
  | false =>
  exact ChordGroupTanG.tan_gen K F a2 a4 a6 x1 y1 xc yc hP hR hy h13 hS3 h1T hf1 hf2 hk hq

end

end ChordGroupTan

#print axioms ChordGroupTan.a_ne_o
#print axioms ChordGroupTan.same_pt
#print axioms ChordGroupTan.assoc_tan
