/-
  lang/ChordGroupTanS — LGL Shimura step, piece E10 (toward assoc_all: the tangent case (P + P) + R = P + (P + R) at
  its special third points). On a curve nonsingular at its points of order 2 (lang/CancelFull), for a point P:
      R = O, R = P, R = −P, R = −2P, R = −3P, and P of order 2 (P + P = O, −P = P)
  (tan_O, tan_P, tan_negP, tan_neg2P, tan_neg3P, tan_two_tors), all from cancellation (cancel_full, cancel_left),
  −(P + Q) = (−P) + (−Q) and commutativity; no coordinates. The positions R = 2P and R = 3P are lang/AssocDbl2 and
  lang/AssocDbl3, the general position lang/AssocTXAff and lang/AssocTY.
    neg3, tan_O, tan_P, tan_negP, tan_neg2P, tan_neg3P, tan_two_tors
  Lean 4 core plus lang/AssocNeg; proofs by rewriting, no axioms.
-/
import lang.AssocNeg

namespace ChordGroupTanS

open DetChain LibRing ChordThird ChordPoint ChordRat TangentThird TangentPoint ChordGroup ChordGroupNeg AssocNeg

section
variable {R : Type} (K : CRing R)

theorem tan_O (F : FD K) (a2 a4 : R) (P : Pt R) : padd K F a2 a4 (padd K F a2 a4 P P) Pt.O = padd K F a2 a4 P (padd K F a2 a4 P Pt.O) := by
  rw [add_O_r K F a2 a4 (padd K F a2 a4 P P), add_O_r K F a2 a4 P]

theorem tan_P (F : FD K) (a2 a4 a6 : R)
    (P : Pt R) (hP : OnC K a2 a4 a6 P) : padd K F a2 a4 (padd K F a2 a4 P P) P = padd K F a2 a4 P (padd K F a2 a4 P P) :=
  add_comm K F a2 a4 a6 (padd K F a2 a4 P P) P (on_add K F a2 a4 a6 P P hP hP) hP

theorem tan_negP (F : FD K) (a2 a4 a6 : R)
    (hns : ∀ x y : R, K.mul y y = gc K a2 a4 a6 x → F.isz (K.add y y) = true → F.isz (dg K a2 a4 x) = false)
    (P : Pt R) (hP : OnC K a2 a4 a6 P) : padd K F a2 a4 (padd K F a2 a4 P P) (pneg K P) = padd K F a2 a4 P (padd K F a2 a4 P (pneg K P)) :=
  assoc_negQ K F a2 a4 a6 hns P P hP hP

theorem tan_neg2P (F : FD K) (a2 a4 a6 : R)
    (hns : ∀ x y : R, K.mul y y = gc K a2 a4 a6 x → F.isz (K.add y y) = true → F.isz (dg K a2 a4 x) = false)
    (P : Pt R) (hP : OnC K a2 a4 a6 P) : padd K F a2 a4 (padd K F a2 a4 P P) (pneg K (padd K F a2 a4 P P)) = padd K F a2 a4 P (padd K F a2 a4 P (pneg K (padd K F a2 a4 P P))) :=
  assoc_negPQ K F a2 a4 a6 hns P P hP hP

/-- P + (−(P + Q)) = −Q. -/
theorem neg3 (F : FD K) (a2 a4 a6 : R)
    (hns : ∀ x y : R, K.mul y y = gc K a2 a4 a6 x → F.isz (K.add y y) = true → F.isz (dg K a2 a4 x) = false)
    (P : Pt R) (hP : OnC K a2 a4 a6 P) (Q : Pt R) (hQ : OnC K a2 a4 a6 Q) : padd K F a2 a4 P (pneg K (padd K F a2 a4 P Q)) = pneg K Q := by
  have hnP := on_neg K a2 a4 a6 P hP
  have hnQ := on_neg K a2 a4 a6 Q hQ
  have k := cancel_left K F a2 a4 a6 hns (pneg K Q) (pneg K P) hnQ hnP
  rw [neg_neg K P] at k
  rw [pneg_add K F a2 a4 P Q]
  exact k

/-- **(P + P) + (−3P) = P + (P + (−3P))**, with 3P = P + 2P. -/
theorem tan_neg3P (F : FD K) (a2 a4 a6 : R)
    (hns : ∀ x y : R, K.mul y y = gc K a2 a4 a6 x → F.isz (K.add y y) = true → F.isz (dg K a2 a4 x) = false)
    (P : Pt R) (hP : OnC K a2 a4 a6 P) :
    padd K F a2 a4 (padd K F a2 a4 P P) (pneg K (padd K F a2 a4 P (padd K F a2 a4 P P))) = padd K F a2 a4 P (padd K F a2 a4 P (pneg K (padd K F a2 a4 P (padd K F a2 a4 P P)))) := by
  have hPP := on_add K F a2 a4 a6 P P hP hP
  rw [neg3 K F a2 a4 a6 hns P hP (padd K F a2 a4 P P) hPP, neg3 K F a2 a4 a6 hns P hP P hP]
  rw [add_comm K F a2 a4 a6 P (padd K F a2 a4 P P) hP hPP]
  exact neg3 K F a2 a4 a6 hns (padd K F a2 a4 P P) hPP P hP

/-- **P of order 2:** if P + P = O and −P = P, then (P + P) + R = P + (P + R). -/
theorem tan_two_tors (F : FD K) (a2 a4 a6 : R)
    (hns : ∀ x y : R, K.mul y y = gc K a2 a4 a6 x → F.isz (K.add y y) = true → F.isz (dg K a2 a4 x) = false)
    (P : Pt R) (hP : OnC K a2 a4 a6 P) (Q : Pt R) (hQ : OnC K a2 a4 a6 Q) (h2 : (padd K F a2 a4 P P) = Pt.O) (hn : pneg K P = P) :
    padd K F a2 a4 (padd K F a2 a4 P P) Q = padd K F a2 a4 P (padd K F a2 a4 P Q) := by
  have k := cancel_left K F a2 a4 a6 hns Q P hQ hP
  rw [hn] at k
  rw [h2, add_O_l K F a2 a4 Q, k]

end

end ChordGroupTanS

#print axioms ChordGroupTanS.tan_O
#print axioms ChordGroupTanS.tan_P
#print axioms ChordGroupTanS.tan_negP
#print axioms ChordGroupTanS.tan_neg2P
#print axioms ChordGroupTanS.neg3
#print axioms ChordGroupTanS.tan_neg3P
#print axioms ChordGroupTanS.tan_two_tors
