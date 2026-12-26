/-
  lang/ChordGroupAssocAll — LGL Shimura step, piece E10 (assoc_all, closed). On a curve y^2 = x^3 + a_2 x^2 + a_4 x + a_6
  over a field datum (lang/ChordGroup.FD) that is nonsingular at its points of order 2 (the hypothesis of
  lang/CancelFull), the chord-tangent group law is associative for all points:
      (P + Q) + S = P + (Q + S)                                                                      (assoc_full)
  from lang/ChordGroupAssoc.assoc_all with the tangent case lang/ChordGroupTan.assoc_tan, whose positions R = 2P and
  R = 3P are lang/ChordGroupD2.d2 and lang/ChordGroupD3.d3.
    assoc_full
  Lean 4 core plus lang/ChordGroupAssoc, lang/ChordGroupD2, lang/ChordGroupD3; no axioms.
-/
import lang.ChordGroupAssoc
import lang.ChordGroupD2
import lang.ChordGroupD3

namespace ChordGroupAssocAll

open DetChain LibRing ChordThird ChordPoint ChordRat TangentThird TangentPoint ChordGroup

section
variable {R : Type} (K : CRing R)

/-- **(P + Q) + S = P + (Q + S)** for all points of the curve. -/
theorem assoc_full (F : FD K) (a2 a4 a6 : R)
    (hns : ∀ x y : R, K.mul y y = gc K a2 a4 a6 x → F.isz (K.add y y) = true → F.isz (dg K a2 a4 x) = false)
    (P Q S : Pt R) (hP : OnC K a2 a4 a6 P) (hQ : OnC K a2 a4 a6 Q) (hS : OnC K a2 a4 a6 S) :
    padd K F a2 a4 (padd K F a2 a4 P Q) S = padd K F a2 a4 P (padd K F a2 a4 Q S) :=
  ChordGroupAssoc.assoc_all K F a2 a4 a6 hns
    (fun P' R' hP' hR' => ChordGroupTan.assoc_tan K F a2 a4 a6 hns P' R' hP' hR'
      (ChordGroupD2.d2 K F a2 a4 a6 hns P' hP') (ChordGroupD3.d3 K F a2 a4 a6 hns P' hP'))
    P Q S hP hQ hS

end

end ChordGroupAssocAll

#print axioms ChordGroupAssocAll.assoc_full
