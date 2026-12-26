/-
  lang/AssocRev — LGL Shimura step, piece E10 (toward assoc_all, step C2: symmetry of the case table). By
  commutativity (lang/ChordGroup.add_comm), associativity for (P, Q, R) is the same statement as for (R, Q, P):
      (R + Q) + P = R + (Q + P)  ⇒  (P + Q) + R = P + (Q + R)                                        (assoc_rev)
  so each degenerate position needs to be proved only up to reversal. With lang/AssocNeg this gives the cases where
  the first point cancels:
      (−Q + Q) + R = −Q + (Q + R)                                                                    (assoc_negP)
      (−(Q + R) + Q) + R = −(Q + R) + (Q + R)                                                        (assoc_negQR)
    assoc_rev, assoc_negP, assoc_negQR
  Lean 4 core plus lang/AssocNeg; proofs by hand, no axioms.
-/
import lang.AssocNeg

namespace AssocRev

open DetChain LibRing ChordThird ChordPoint ChordRat TangentThird TangentPoint ChordGroup ChordGroupNeg AssocNeg

section
variable {R : Type} (K : CRing R)

/-- **associativity is symmetric under reversing the three points.** -/
theorem assoc_rev (F : FD K) (a2 a4 a6 : R) (P Q S : Pt R) (hP : OnC K a2 a4 a6 P) (hQ : OnC K a2 a4 a6 Q)
    (hS : OnC K a2 a4 a6 S)
    (h : padd K F a2 a4 (padd K F a2 a4 S Q) P = padd K F a2 a4 S (padd K F a2 a4 Q P)) :
    padd K F a2 a4 (padd K F a2 a4 P Q) S = padd K F a2 a4 P (padd K F a2 a4 Q S) := by
  have hPQ := on_add K F a2 a4 a6 P Q hP hQ
  have hQS := on_add K F a2 a4 a6 Q S hQ hS
  rw [add_comm K F a2 a4 a6 (padd K F a2 a4 P Q) S hPQ hS, add_comm K F a2 a4 a6 P Q hP hQ,
    add_comm K F a2 a4 a6 P (padd K F a2 a4 Q S) hP hQS, add_comm K F a2 a4 a6 Q S hQ hS]
  exact h.symm

/-- **(−Q + Q) + R = −Q + (Q + R).** -/
theorem assoc_negP (F : FD K) (a2 a4 a6 : R)
    (hns : ∀ x y : R, K.mul y y = gc K a2 a4 a6 x → F.isz (K.add y y) = true → F.isz (dg K a2 a4 x) = false)
    (Q S : Pt R) (hQ : OnC K a2 a4 a6 Q) (hS : OnC K a2 a4 a6 S) :
    padd K F a2 a4 (padd K F a2 a4 (pneg K Q) Q) S = padd K F a2 a4 (pneg K Q) (padd K F a2 a4 Q S) := by
  have hnQ := on_neg K a2 a4 a6 Q hQ
  have e : padd K F a2 a4 (pneg K Q) Q = Pt.O := by
    rw [add_comm K F a2 a4 a6 (pneg K Q) Q hnQ hQ]
    exact add_neg K F a2 a4 Q
  rw [e, cancel_left K F a2 a4 a6 hns S Q hS hQ]
  rfl

/-- **(−(Q + R) + Q) + R = −(Q + R) + (Q + R).** -/
theorem assoc_negQR (F : FD K) (a2 a4 a6 : R)
    (hns : ∀ x y : R, K.mul y y = gc K a2 a4 a6 x → F.isz (K.add y y) = true → F.isz (dg K a2 a4 x) = false)
    (Q S : Pt R) (hQ : OnC K a2 a4 a6 Q) (hS : OnC K a2 a4 a6 S) :
    padd K F a2 a4 (padd K F a2 a4 (pneg K (padd K F a2 a4 Q S)) Q) S
      = padd K F a2 a4 (pneg K (padd K F a2 a4 Q S)) (padd K F a2 a4 Q S) := by
  have hQS := on_add K F a2 a4 a6 Q S hQ hS
  have hn := on_neg K a2 a4 a6 _ hQS
  apply assoc_rev K F a2 a4 a6 _ Q S hn hQ hS
  have k := assoc_negPQ K F a2 a4 a6 hns S Q hS hQ
  have e : pneg K (padd K F a2 a4 S Q) = pneg K (padd K F a2 a4 Q S) := by
    rw [add_comm K F a2 a4 a6 S Q hS hQ]
  rw [e] at k
  exact k

end

end AssocRev

#print axioms AssocRev.assoc_rev
#print axioms AssocRev.assoc_negP
#print axioms AssocRev.assoc_negQR
