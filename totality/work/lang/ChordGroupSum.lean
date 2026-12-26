/-
  lang/ChordGroupSum — LGL Shimura step, piece E10 (toward assoc_all: the position R = P + Q). On a curve nonsingular
  at its points of order 2 (the hypothesis of lang/CancelFull), for points P, Q and T = P + Q, if the tangent case of
  associativity holds at T for the third point −P,
      (T + T) + (−P) = T + (T + (−P)),
  then
      (P + Q) + (P + Q) = P + (Q + (P + Q))                                                          (assoc_sum)
  by 2T = ((2T) + (−P)) + P (lang/CancelFull.cancel_full, neg_neg), T + (−P) = (Q + P) + (−P) = Q and commutativity
  (lang/ChordGroup.add_comm); no certificate. So the position R = P + Q of assoc_all reduces to the tangent case.
    tan_minus, assoc_sum
  Lean 4 core plus lang/AssocNeg; proofs by rewriting, no axioms.
-/
import lang.AssocNeg

namespace ChordGroupSum

open DetChain LibRing ChordThird ChordPoint ChordRat TangentThird TangentPoint ChordGroup ChordGroupNeg AssocNeg

section
variable {R : Type} (K : CRing R)

/-- **(P + Q) + (−P) = Q.** -/
theorem tan_minus (F : FD K) (a2 a4 a6 : R)
    (hns : ∀ x y : R, K.mul y y = gc K a2 a4 a6 x → F.isz (K.add y y) = true → F.isz (dg K a2 a4 x) = false)
    (P Q : Pt R) (hP : OnC K a2 a4 a6 P) (hQ : OnC K a2 a4 a6 Q) :
    padd K F a2 a4 (padd K F a2 a4 P Q) (pneg K P) = Q := by
  rw [add_comm K F a2 a4 a6 P Q hP hQ]
  exact CancelFull.cancel_full K F a2 a4 a6 hns Q P hQ hP

/-- **(P + Q) + (P + Q) = P + (Q + (P + Q))**, from the tangent case at T = P + Q. -/
theorem assoc_sum (F : FD K) (a2 a4 a6 : R)
    (hns : ∀ x y : R, K.mul y y = gc K a2 a4 a6 x → F.isz (K.add y y) = true → F.isz (dg K a2 a4 x) = false)
    (P Q : Pt R) (hP : OnC K a2 a4 a6 P) (hQ : OnC K a2 a4 a6 Q)
    (htan : padd K F a2 a4 (padd K F a2 a4 (padd K F a2 a4 P Q) (padd K F a2 a4 P Q)) (pneg K P)
      = padd K F a2 a4 (padd K F a2 a4 P Q) (padd K F a2 a4 (padd K F a2 a4 P Q) (pneg K P))) :
    padd K F a2 a4 (padd K F a2 a4 P Q) (padd K F a2 a4 P Q)
      = padd K F a2 a4 P (padd K F a2 a4 Q (padd K F a2 a4 P Q)) := by
  have hT := on_add K F a2 a4 a6 P Q hP hQ
  have hnP := on_neg K a2 a4 a6 P hP
  have hTT := on_add K F a2 a4 a6 (padd K F a2 a4 P Q) (padd K F a2 a4 P Q) hT hT
  have c1 := CancelFull.cancel_full K F a2 a4 a6 hns (padd K F a2 a4 (padd K F a2 a4 P Q) (padd K F a2 a4 P Q))
    (pneg K P) hTT hnP
  rw [neg_neg K P, htan, tan_minus K F a2 a4 a6 hns P Q hP hQ] at c1
  have hTQ := on_add K F a2 a4 a6 (padd K F a2 a4 P Q) Q hT hQ
  rw [add_comm K F a2 a4 a6 (padd K F a2 a4 (padd K F a2 a4 P Q) Q) P hTQ hP,
    add_comm K F a2 a4 a6 (padd K F a2 a4 P Q) Q hT hQ] at c1
  exact c1.symm

end

end ChordGroupSum

#print axioms ChordGroupSum.tan_minus
#print axioms ChordGroupSum.assoc_sum
