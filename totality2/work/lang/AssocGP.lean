/-
  lang/AssocGP — LGL Shimura step, piece E10 (associativity of the group law in general position). For points
  P_a, P_b, P_c of y^2 = x^3 + a_2 x^2 + a_4 x + a_6 over field data (lang/ChordGroup.FD) with
      x_a ≠ x_b,  x_b ≠ x_c,  x(P_a + P_b) ≠ x_c,  x_a ≠ x(P_b + P_c)
  (non-zero for the zero test), the group law padd satisfies
      (P_a + P_b) + P_c = P_a + (P_b + P_c)                                                          (assoc_gp)
  from lang/AssocXAff.assoc_x and lang/AssocYAff.assoc_y; the four sums are chord sums (sum_chord).
    sum_chord, assoc_gp
  Lean 4 core plus lang/ChordGroup, lang/AssocXAff, lang/AssocYAff; proofs by hand, no axioms.
-/
import lang.ChordGroup
import lang.AssocXAff
import lang.AssocYAff

namespace AssocGP

open DetChain LibRing ChordThird ChordPoint ChordRat ChordGroup

section
variable {R : Type} (K : CRing R)

/-- the sum of two affine points with different x is the chord sum. -/
theorem sum_chord (F : FD K) (a2 a4 x1 y1 x2 y2 : R) (h : F.isz (K.add x1 (K.neg x2)) = false) :
    padd K F a2 a4 (Pt.A x1 y1) (Pt.A x2 y2) = chordP K a2 x1 y1 x2 y2 (F.inv (K.add x1 (K.neg x2))) := by
  show addA K F a2 a4 x1 y1 x2 y2 = chordP K a2 x1 y1 x2 y2 (F.inv (K.add x1 (K.neg x2)))
  unfold addA
  rw [h]

/-- **(P_a + P_b) + P_c = P_a + (P_b + P_c)** in general position. -/
theorem assoc_gp (F : FD K) (a2 a4 a6 xa ya xb yb xc yc : R) (h1 : K.mul ya ya = gc K a2 a4 a6 xa)
    (h2 : K.mul yb yb = gc K a2 a4 a6 xb) (h3 : K.mul yc yc = gc K a2 a4 a6 xc)
    (hab : F.isz (K.add xa (K.neg xb)) = false) (hbc : F.isz (K.add xb (K.neg xc)) = false)
    (hS : F.isz (K.add (x3 K (pp K a2 (slope K ya yb (F.inv (K.add xa (K.neg xb))))) xa xb) (K.neg xc)) = false)
    (hT : F.isz (K.add xa (K.neg (x3 K (pp K a2 (slope K yb yc (F.inv (K.add xb (K.neg xc))))) xb xc))) = false) :
    padd K F a2 a4 (padd K F a2 a4 (Pt.A xa ya) (Pt.A xb yb)) (Pt.A xc yc)
      = padd K F a2 a4 (Pt.A xa ya) (padd K F a2 a4 (Pt.A xb yb) (Pt.A xc yc)) := by
  rw [sum_chord K F a2 a4 xa ya xb yb hab, sum_chord K F a2 a4 xb yb xc yc hbc]
  have eL : padd K F a2 a4 (chordP K a2 xa ya xb yb (F.inv (K.add xa (K.neg xb)))) (Pt.A xc yc)
      = chordP K a2 (x3 K (pp K a2 (slope K ya yb (F.inv (K.add xa (K.neg xb))))) xa xb) (ySum K a2 xa ya xb yb (F.inv (K.add xa (K.neg xb)))) xc yc (F.inv (K.add (x3 K (pp K a2 (slope K ya yb (F.inv (K.add xa (K.neg xb))))) xa xb) (K.neg xc))) :=
    sum_chord K F a2 a4 (x3 K (pp K a2 (slope K ya yb (F.inv (K.add xa (K.neg xb))))) xa xb) (ySum K a2 xa ya xb yb (F.inv (K.add xa (K.neg xb)))) xc yc hS
  have eR : padd K F a2 a4 (Pt.A xa ya) (chordP K a2 xb yb xc yc (F.inv (K.add xb (K.neg xc))))
      = chordP K a2 xa ya (x3 K (pp K a2 (slope K yb yc (F.inv (K.add xb (K.neg xc))))) xb xc) (ySum K a2 xb yb xc yc (F.inv (K.add xb (K.neg xc)))) (F.inv (K.add xa (K.neg (x3 K (pp K a2 (slope K yb yc (F.inv (K.add xb (K.neg xc))))) xb xc)))) :=
    sum_chord K F a2 a4 xa ya (x3 K (pp K a2 (slope K yb yc (F.inv (K.add xb (K.neg xc))))) xb xc) (ySum K a2 xb yb xc yc (F.inv (K.add xb (K.neg xc)))) hT
  rw [eL, eR]
  have ex := AssocXAff.assoc_x K xa xb xc ya yb yc a2 a4 a6 _ _ _ _ h1 h2 h3 (F.hi _ hab) (F.hi _ hS) (F.hi _ hbc) (F.hi _ hT)
  have ey := AssocYAff.assoc_y K xa xb xc ya yb yc a2 a4 a6 _ _ _ _ h1 h2 h3 (F.hi _ hab) (F.hi _ hS) (F.hi _ hbc) (F.hi _ hT)
  unfold chordP
  rw [ex, ey]

end

end AssocGP

#print axioms AssocGP.sum_chord
#print axioms AssocGP.assoc_gp
