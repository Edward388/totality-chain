/-
  lang/AssocNeg — LGL Shimura step, piece E10 (toward assoc_all, step C2 (a): associativity when the third point
  cancels). On a curve nonsingular at its points of order 2 (the hypothesis of lang/CancelFull), for points P, Q:
      −Q is on the curve                                                                             (on_neg)
      (−Q) + (Q + P) = P                                                                             (cancel_left)
      (P + Q) + (−Q) = P + (Q + (−Q))                                                                (assoc_negQ)
      (P + Q) + (−(P + Q)) = P + (Q + (−(P + Q)))                                                    (assoc_negPQ)
  from lang/CancelFull.cancel_full, commutativity (lang/ChordGroup.add_comm) and −(P + Q) = (−P) + (−Q)
  (lang/ChordGroupNeg.pneg_add).
    on_neg, cancel_left, assoc_negQ, assoc_negPQ
  Lean 4 core plus lang/CancelFull, lang/ChordGroupNeg; proofs by hand (lib_ring), no axioms.
-/
import lang.CancelFull
import lang.ChordGroupNeg

namespace AssocNeg

open DetChain LibRing ChordThird ChordPoint ChordRat TangentThird TangentPoint ChordGroup ChordGroupNeg

section
variable {R : Type} (K : CRing R)

/-- −Q is on the curve. -/
theorem on_neg (a2 a4 a6 : R) : ∀ Q : Pt R, OnC K a2 a4 a6 Q → OnC K a2 a4 a6 (pneg K Q)
  | Pt.O, _ => trivial
  | Pt.A x y, h => by
    have h' : K.mul y y = gc K a2 a4 a6 x := h
    show K.mul (K.neg y) (K.neg y) = gc K a2 a4 a6 x
    have e : K.mul (K.neg y) (K.neg y) = K.mul y y := by lib_ring
    rw [e]
    exact h'

/-- **(−Q) + (Q + P) = P.** -/
theorem cancel_left (F : FD K) (a2 a4 a6 : R)
    (hns : ∀ x y : R, K.mul y y = gc K a2 a4 a6 x → F.isz (K.add y y) = true → F.isz (dg K a2 a4 x) = false)
    (P Q : Pt R) (hP : OnC K a2 a4 a6 P) (hQ : OnC K a2 a4 a6 Q) :
    padd K F a2 a4 (pneg K Q) (padd K F a2 a4 Q P) = P := by
  have hQP := on_add K F a2 a4 a6 Q P hQ hP
  have hnQ := on_neg K a2 a4 a6 Q hQ
  rw [add_comm K F a2 a4 a6 (pneg K Q) (padd K F a2 a4 Q P) hnQ hQP, add_comm K F a2 a4 a6 Q P hQ hP]
  exact CancelFull.cancel_full K F a2 a4 a6 hns P Q hP hQ

/-- **(P + Q) + (−Q) = P + (Q + (−Q)).** -/
theorem assoc_negQ (F : FD K) (a2 a4 a6 : R)
    (hns : ∀ x y : R, K.mul y y = gc K a2 a4 a6 x → F.isz (K.add y y) = true → F.isz (dg K a2 a4 x) = false)
    (P Q : Pt R) (hP : OnC K a2 a4 a6 P) (hQ : OnC K a2 a4 a6 Q) :
    padd K F a2 a4 (padd K F a2 a4 P Q) (pneg K Q) = padd K F a2 a4 P (padd K F a2 a4 Q (pneg K Q)) := by
  rw [CancelFull.cancel_full K F a2 a4 a6 hns P Q hP hQ, add_neg K F a2 a4 Q, add_O_r K F a2 a4 P]

/-- **(P + Q) + (−(P + Q)) = P + (Q + (−(P + Q))).** -/
theorem assoc_negPQ (F : FD K) (a2 a4 a6 : R)
    (hns : ∀ x y : R, K.mul y y = gc K a2 a4 a6 x → F.isz (K.add y y) = true → F.isz (dg K a2 a4 x) = false)
    (P Q : Pt R) (hP : OnC K a2 a4 a6 P) (hQ : OnC K a2 a4 a6 Q) :
    padd K F a2 a4 (padd K F a2 a4 P Q) (pneg K (padd K F a2 a4 P Q))
      = padd K F a2 a4 P (padd K F a2 a4 Q (pneg K (padd K F a2 a4 P Q))) := by
  have hnP := on_neg K a2 a4 a6 P hP
  have hnQ := on_neg K a2 a4 a6 Q hQ
  have e : padd K F a2 a4 Q (pneg K (padd K F a2 a4 P Q)) = pneg K P := by
    rw [pneg_add K F a2 a4 P Q, add_comm K F a2 a4 a6 (pneg K P) (pneg K Q) hnP hnQ]
    have k := cancel_left K F a2 a4 a6 hns (pneg K P) (pneg K Q) hnP hnQ
    rw [neg_neg K Q] at k
    exact k
  rw [e, add_neg K F a2 a4 P, add_neg K F a2 a4 (padd K F a2 a4 P Q)]

end

end AssocNeg

#print axioms AssocNeg.on_neg
#print axioms AssocNeg.cancel_left
#print axioms AssocNeg.assoc_negQ
#print axioms AssocNeg.assoc_negPQ
