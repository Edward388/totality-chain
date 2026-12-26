/-
  lang/ChordGroupAssoc — LGL Shimura step, piece E10 (assoc_all: associativity of the group law lang/ChordGroup for
  all points). On a curve nonsingular at its points of order 2 (lang/CancelFull), if the tangent case
  (P + P) + R = P + (P + R) holds for all points P, R (hypothesis hTan; lang/ChordGroupTan.assoc_tan), then for all
  points P, Q, S of the curve
      (P + Q) + S = P + (Q + S)                                                                      (assoc_all)
  Case split: a point is O (lang/ChordGroupNeg.assoc_O1-3); each x-coincidence blocking the general position
  (lang/AssocGP.assoc_gp) gives two points equal or opposite (lang/ChordGroupTan.same_pt): Q = P (hTan), Q = −P
  (cancellation), S = Q (hTan with lang/AssocRev.assoc_rev), S = −Q (lang/AssocNeg.assoc_negQ), S = P + Q
  (lang/ChordGroupSum.assoc_sum), S = −(P + Q) (assoc_negPQ), P = Q + S (assoc_sum with assoc_rev),
  P = −(Q + S) (lang/AssocRev.assoc_negQR).
    assoc_all
  Lean 4 core plus lang/ChordGroupTan, lang/ChordGroupSum, lang/AssocRev, lang/AssocGP; proofs by case analysis and
  rewriting, no axioms.
-/
import lang.ChordGroupTan
import lang.ChordGroupSum
import lang.AssocRev
import lang.AssocGP

namespace ChordGroupAssoc

open DetChain LibRing ChordThird ChordPoint ChordRat TangentThird TangentPoint ChordGroup ChordGroupNeg AssocNeg

section
variable {R : Type} (K : CRing R)

/-- **(P + Q) + S = P + (Q + S)** for all points of the curve, given the tangent case. -/
theorem assoc_all (F : FD K) (a2 a4 a6 : R)
    (hns : ∀ x y : R, K.mul y y = gc K a2 a4 a6 x → F.isz (K.add y y) = true → F.isz (dg K a2 a4 x) = false)
    (hTan : ∀ P R0 : Pt R, OnC K a2 a4 a6 P → OnC K a2 a4 a6 R0 →
      padd K F a2 a4 (padd K F a2 a4 P P) R0 = padd K F a2 a4 P (padd K F a2 a4 P R0))
    (P Q S : Pt R) (hP : OnC K a2 a4 a6 P) (hQ : OnC K a2 a4 a6 Q) (hS : OnC K a2 a4 a6 S) :
    padd K F a2 a4 (padd K F a2 a4 P Q) S = padd K F a2 a4 P (padd K F a2 a4 Q S) := by
  cases P with
  | O => exact assoc_O1 K F a2 a4 Q S
  | A xa ya =>
  cases Q with
  | O => exact assoc_O2 K F a2 a4 (Pt.A xa ya) S
  | A xb yb =>
  cases S with
  | O => exact assoc_O3 K F a2 a4 (Pt.A xa ya) (Pt.A xb yb)
  | A xc yc =>
  cases hab : F.isz (K.add xa (K.neg xb)) with
  | true =>
    have ex := eq_of_isz K F xa xb hab
    cases ChordGroupTan.same_pt K F a2 a4 a6 (Pt.A xb yb) (Pt.A xa ya) xb yb xa ya rfl rfl ex.symm hQ hP with
    | inl k =>
      rw [k]
      exact hTan (Pt.A xa ya) (Pt.A xc yc) hP hS
    | inr k =>
      rw [k, add_neg K F a2 a4 (Pt.A xa ya), add_O_l K F a2 a4 (Pt.A xc yc)]
      have c := cancel_left K F a2 a4 a6 hns (Pt.A xc yc) (pneg K (Pt.A xa ya)) hS (on_neg K a2 a4 a6 (Pt.A xa ya) hP)
      rw [neg_neg K (Pt.A xa ya)] at c
      exact c.symm
  | false =>
  have hPQ : (padd K F a2 a4 (Pt.A xa ya) (Pt.A xb yb)) = Pt.A (x3 K (pp K a2 (slope K ya yb (F.inv (K.add xa (K.neg xb))))) xa xb) (ySum K a2 xa ya xb yb (F.inv (K.add xa (K.neg xb)))) := AssocGP.sum_chord K F a2 a4 xa ya xb yb hab
  cases hbc : F.isz (K.add xb (K.neg xc)) with
  | true =>
    have ex := eq_of_isz K F xb xc hbc
    cases ChordGroupTan.same_pt K F a2 a4 a6 (Pt.A xc yc) (Pt.A xb yb) xc yc xb yb rfl rfl ex.symm hS hQ with
    | inl k =>
      rw [k]
      exact AssocRev.assoc_rev K F a2 a4 a6 (Pt.A xa ya) (Pt.A xb yb) (Pt.A xb yb) hP hQ hQ (hTan (Pt.A xb yb) (Pt.A xa ya) hQ hP)
    | inr k =>
      rw [k]
      exact assoc_negQ K F a2 a4 a6 hns (Pt.A xa ya) (Pt.A xb yb) hP hQ
  | false =>
  have hQS : (padd K F a2 a4 (Pt.A xb yb) (Pt.A xc yc)) = Pt.A (x3 K (pp K a2 (slope K yb yc (F.inv (K.add xb (K.neg xc))))) xb xc) (ySum K a2 xb yb xc yc (F.inv (K.add xb (K.neg xc)))) := AssocGP.sum_chord K F a2 a4 xb yb xc yc hbc
  have oPQ := on_add K F a2 a4 a6 (Pt.A xa ya) (Pt.A xb yb) hP hQ
  have oQS := on_add K F a2 a4 a6 (Pt.A xb yb) (Pt.A xc yc) hQ hS
  cases hS3 : F.isz (K.add (x3 K (pp K a2 (slope K ya yb (F.inv (K.add xa (K.neg xb))))) xa xb) (K.neg xc)) with
  | true =>
    have ex := eq_of_isz K F (x3 K (pp K a2 (slope K ya yb (F.inv (K.add xa (K.neg xb))))) xa xb) xc hS3
    cases ChordGroupTan.same_pt K F a2 a4 a6 (Pt.A xc yc) (padd K F a2 a4 (Pt.A xa ya) (Pt.A xb yb)) xc yc (x3 K (pp K a2 (slope K ya yb (F.inv (K.add xa (K.neg xb))))) xa xb) (ySum K a2 xa ya xb yb (F.inv (K.add xa (K.neg xb)))) rfl hPQ ex.symm hS oPQ with
    | inl k =>
      rw [k]
      exact ChordGroupSum.assoc_sum K F a2 a4 a6 hns (Pt.A xa ya) (Pt.A xb yb) hP hQ
        (hTan (padd K F a2 a4 (Pt.A xa ya) (Pt.A xb yb)) (pneg K (Pt.A xa ya)) oPQ (on_neg K a2 a4 a6 (Pt.A xa ya) hP))
    | inr k =>
      rw [k]
      exact assoc_negPQ K F a2 a4 a6 hns (Pt.A xa ya) (Pt.A xb yb) hP hQ
  | false =>
  cases hT : F.isz (K.add xa (K.neg (x3 K (pp K a2 (slope K yb yc (F.inv (K.add xb (K.neg xc))))) xb xc))) with
  | true =>
    have ex := eq_of_isz K F xa (x3 K (pp K a2 (slope K yb yc (F.inv (K.add xb (K.neg xc))))) xb xc) hT
    cases ChordGroupTan.same_pt K F a2 a4 a6 (Pt.A xa ya) (padd K F a2 a4 (Pt.A xb yb) (Pt.A xc yc)) xa ya (x3 K (pp K a2 (slope K yb yc (F.inv (K.add xb (K.neg xc))))) xb xc) (ySum K a2 xb yb xc yc (F.inv (K.add xb (K.neg xc)))) rfl hQS ex hP oQS with
    | inl k =>
      rw [k]
      apply AssocRev.assoc_rev K F a2 a4 a6 (padd K F a2 a4 (Pt.A xb yb) (Pt.A xc yc)) (Pt.A xb yb) (Pt.A xc yc) oQS hQ hS
      rw [add_comm K F a2 a4 a6 (Pt.A xc yc) (Pt.A xb yb) hS hQ]
      have h := ChordGroupSum.assoc_sum K F a2 a4 a6 hns (Pt.A xc yc) (Pt.A xb yb) hS hQ
        (hTan (padd K F a2 a4 (Pt.A xc yc) (Pt.A xb yb)) (pneg K (Pt.A xc yc)) (on_add K F a2 a4 a6 (Pt.A xc yc) (Pt.A xb yb) hS hQ) (on_neg K a2 a4 a6 (Pt.A xc yc) hS))
      rw [add_comm K F a2 a4 a6 (Pt.A xc yc) (Pt.A xb yb) hS hQ] at h
      exact h
    | inr k =>
      rw [k]
      exact AssocRev.assoc_negQR K F a2 a4 a6 hns (Pt.A xb yb) (Pt.A xc yc) hQ hS
  | false =>
  exact AssocGP.assoc_gp K F a2 a4 a6 xa ya xb yb xc yc hP hQ hS hab hbc hS3 hT

end

end ChordGroupAssoc

#print axioms ChordGroupAssoc.assoc_all
