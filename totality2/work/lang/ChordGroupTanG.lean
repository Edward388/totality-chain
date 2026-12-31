/-
  lang/ChordGroupTanG — LGL Shimura step, piece E10 (toward assoc_all: the tangent case (P + P) + R = P + (P + R) of the
  group law lang/ChordGroup in general position). For affine points P = (x_1, y_1), R = (x_3, y_3) of the curve over a
  field datum F, with 2y_1 ≠ 0 and the x-differences used by lang/AssocTXAff.assoc_tx and lang/AssocTY.assoc_ty
  nonzero (x_1 ≠ x_3, x(2P) ≠ x_3, x_1 ≠ x(P + R), x(2P + R) ≠ x_1, x(P + (P + R)) ≠ x_1, and for Q = R + (−P):
  x(2P) ≠ x_Q, x_1 ≠ x_Q),
      padd (padd P P) R = padd P (padd P R)                                                          (tan_gen)
  sum_tan computes P + P as the tangent point.
    sum_tan, tan_gen
  Lean 4 core plus lang/AssocTY, lang/AssocGP, lang/CancelSame; proofs by rewriting, no axioms.
-/
import lang.AssocTY
import lang.AssocGP
import lang.CancelSame

namespace ChordGroupTanG

open DetChain LibRing ChordThird ChordPoint ChordRat TangentThird TangentPoint ChordGroup ChordGroupNeg

section
variable {R : Type} (K : CRing R)

/-- P + P is the tangent point when 2y ≠ 0. -/
theorem sum_tan (F : FD K) (a2 a4 x y : R) (hy : F.isz (K.add y y) = false) :
    padd K F a2 a4 (Pt.A x y) (Pt.A x y) = tanP K a2 a4 x y (F.inv (K.add y y)) := by
  have hx := isz_of_zero K F (K.add x (K.neg x)) (by lib_ring)
  show addA K F a2 a4 x y x y = tanP K a2 a4 x y (F.inv (K.add y y))
  unfold addA
  rw [hx, hy]

/-- **(P + P) + R = P + (P + R)** in general position. -/
theorem tan_gen (F : FD K) (a2 a4 a6 x1 y1 xc yc : R) (h1 : K.mul y1 y1 = gc K a2 a4 a6 x1)
    (h3 : K.mul yc yc = gc K a2 a4 a6 xc) (hy : F.isz (K.add y1 y1) = false)
    (h13 : F.isz (K.add x1 (K.neg xc)) = false)
    (hS3 : F.isz (K.add (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1) (K.neg xc)) = false)
    (h1T : F.isz (K.add x1 (K.neg (x3 K (pp K a2 (slope K y1 yc (F.inv (K.add x1 (K.neg xc))))) x1 xc))) = false)
    (hf1 : F.isz (K.add (x3 K (pp K a2 (slope K (K.neg (K.add (K.mul (tslope K a2 a4 x1 (F.inv (K.add y1 y1))) (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1)) (cs K x1 y1 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))))) yc (F.inv (K.add (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1) (K.neg xc))))) (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1) xc) (K.neg x1)) = false)
    (hf2 : F.isz (K.add (x3 K (pp K a2 (slope K y1 (ySum K a2 x1 y1 xc yc (F.inv (K.add x1 (K.neg xc)))) (F.inv (K.add x1 (K.neg (x3 K (pp K a2 (slope K y1 yc (F.inv (K.add x1 (K.neg xc))))) x1 xc)))))) x1 (x3 K (pp K a2 (slope K y1 yc (F.inv (K.add x1 (K.neg xc))))) x1 xc)) (K.neg x1)) = false)
    (hk : F.isz (K.add (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1) (K.neg (x3 K (pp K a2 (slope K yc (K.neg y1) (F.inv (K.add xc (K.neg x1))))) xc x1))) = false)
    (hq : F.isz (K.add x1 (K.neg (x3 K (pp K a2 (slope K yc (K.neg y1) (F.inv (K.add xc (K.neg x1))))) xc x1))) = false) :
    padd K F a2 a4 (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)) (Pt.A xc yc)
      = padd K F a2 a4 (Pt.A x1 y1) (padd K F a2 a4 (Pt.A x1 y1) (Pt.A xc yc)) := by
  have h31 : F.isz (K.add xc (K.neg x1)) = false := by
    have e : K.add xc (K.neg x1) = K.neg (K.add x1 (K.neg xc)) := by lib_ring
    rw [e, isz_neg K F]
    exact h13
  rw [sum_tan K F a2 a4 x1 y1 hy, AssocGP.sum_chord K F a2 a4 x1 y1 xc yc h13]
  unfold tanP chordP
  rw [AssocGP.sum_chord K F a2 a4 _ _ xc yc hS3, AssocGP.sum_chord K F a2 a4 x1 y1 _ _ h1T]
  unfold chordP
  exact CancelSame.ptA_eq' _ _ _ _
    (AssocTXAff.assoc_tx K x1 xc y1 yc a2 a4 a6 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg xc))) (F.inv (K.add (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1) (K.neg xc))) (F.inv (K.add x1 (K.neg (x3 K (pp K a2 (slope K y1 yc (F.inv (K.add x1 (K.neg xc))))) x1 xc)))) h1 h3 (F.hi _ hy) (F.hi _ h13)
      (F.hi _ hS3) (F.hi _ h1T))
    (AssocTY.assoc_ty K x1 xc y1 yc a2 a4 a6 (F.inv (K.add y1 y1)) (F.inv (K.add x1 (K.neg xc))) (F.inv (K.add (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1) (K.neg xc))) (F.inv (K.add x1 (K.neg (x3 K (pp K a2 (slope K y1 yc (F.inv (K.add x1 (K.neg xc))))) x1 xc)))) (F.inv (K.add (x3 K (pp K a2 (slope K (K.neg (K.add (K.mul (tslope K a2 a4 x1 (F.inv (K.add y1 y1))) (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1)) (cs K x1 y1 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))))) yc (F.inv (K.add (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1) (K.neg xc))))) (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1) xc) (K.neg x1)))
      (F.inv (K.add (x3 K (pp K a2 (slope K y1 (ySum K a2 x1 y1 xc yc (F.inv (K.add x1 (K.neg xc)))) (F.inv (K.add x1 (K.neg (x3 K (pp K a2 (slope K y1 yc (F.inv (K.add x1 (K.neg xc))))) x1 xc)))))) x1 (x3 K (pp K a2 (slope K y1 yc (F.inv (K.add x1 (K.neg xc))))) x1 xc)) (K.neg x1))) (F.inv (K.add xc (K.neg x1))) (F.inv (K.add (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1) (K.neg (x3 K (pp K a2 (slope K yc (K.neg y1) (F.inv (K.add xc (K.neg x1))))) xc x1))))
      (F.inv (K.add x1 (K.neg (x3 K (pp K a2 (slope K yc (K.neg y1) (F.inv (K.add xc (K.neg x1))))) xc x1)))) h1 h3 (F.hi _ hy) (F.hi _ h13) (F.hi _ hS3) (F.hi _ h1T)
      (F.hi _ hf1) (F.hi _ hf2) (F.hi _ h31) (F.hi _ hk) (F.hi _ hq))

end

end ChordGroupTanG

#print axioms ChordGroupTanG.sum_tan
#print axioms ChordGroupTanG.tan_gen
