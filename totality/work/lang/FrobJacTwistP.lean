/-
  lang/FrobJacTwistP — LGL Shimura step E9 (any genus: the quadratic twist through paired roots). The twist has
  roots (−r_i, −s_i); with r_i s_i = q (lang/FrobJacPair):
      the negated pairs still multiply to q                                                        (allQ_neg)
      #J'(F_q) = Π (1 + q + a_i)                                                                    (twist_count)
      #J(F_q) · #J'(F_q) = #J(F_(q^2))                                                              (twist_prod)
    negP, allQ_neg, twist_count, twist_prod
  Lean 4 core plus lang/FrobJacPairN; proofs by structural recursion and lib_ring, no axioms.
-/
import lang.FrobJacPairN

namespace FrobJacTwistP

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- the twisted pairs (−r_i, −s_i). -/
def negP : List (R × R) → List (R × R)
  | [] => []
  | p :: ps => (K.neg p.1, K.neg p.2) :: negP ps

/-- **The twisted pairs multiply to q.** -/
theorem allQ_neg (q : R) : ∀ l : List (R × R), FrobJacPair.allQ K q l → FrobJacPair.allQ K q (negP K l)
  | [], _ => True.intro
  | p :: ps, h => by
    refine ⟨?_, allQ_neg q ps h.2⟩
    show K.mul (K.neg p.1) (K.neg p.2) = q
    rw [← h.1]
    lib_ring

/-- **#J'(F_q) = Π (1 + q + a_i).** -/
theorem twist_count (q : R) : ∀ l : List (R × R), FrobJacPair.allQ K q l →
    FrobJacPair.prodP K (negP K l) = FrobJacPair.prodA K q (negP K l)
  | l, h => FrobJacPair.jac_pair K q (negP K l) (allQ_neg K q l h)

/-- **#J(F_q) · #J'(F_q) = #J(F_(q^2)).** -/
theorem twist_prod : ∀ l : List (R × R),
    K.mul (FrobJacPair.prodP K l) (FrobJacPair.prodP K (negP K l)) = FrobJacPair.prodP K (FrobJacPairN.powP K 2 l)
  | [] => by
    show K.mul K.one K.one = K.one
    lib_ring
  | p :: ps => by
    show K.mul (K.mul (K.mul (K.add K.one (K.neg p.1)) (K.add K.one (K.neg p.2))) (FrobJacPair.prodP K ps))
        (K.mul (K.mul (K.add K.one (K.neg (K.neg p.1))) (K.add K.one (K.neg (K.neg p.2)))) (FrobJacPair.prodP K (negP K ps)))
      = K.mul (K.mul (K.add K.one (K.neg (K.mul p.1 (K.mul p.1 K.one)))) (K.add K.one (K.neg (K.mul p.2 (K.mul p.2 K.one)))))
          (FrobJacPair.prodP K (FrobJacPairN.powP K 2 ps))
    rw [← twist_prod ps]
    lib_ring

end

end FrobJacTwistP

#print axioms FrobJacTwistP.negP
#print axioms FrobJacTwistP.allQ_neg
#print axioms FrobJacTwistP.twist_count
#print axioms FrobJacTwistP.twist_prod
