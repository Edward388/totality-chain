/-
  lang/FrobJacGenus3Twist — LGL Shimura step E9 (genus 3): the quadratic twist through σ_1, σ_2, σ_3. With the
  twist of lang/FrobJacTwistP (traces a_i ↦ −a_i):
      #J'(F_q) = (1 + q)^3 + (1 + q)^2 σ_1 + (1 + q) σ_2 + σ_3                                      (twist_sym3)
  the genus-3 analogue of lang/FrobJacGenus2Q2.twist_sym (compare lang/FrobJacGenus3Sym.jac_sym3).
    twist_sym3
  Lean 4 core plus lang/FrobJacTwistP; proofs by lib_ring, no axioms.
-/
import lang.FrobJacTwistP

namespace FrobJacGenus3Twist

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **#J'(F_q) = (1 + q)^3 + (1 + q)^2 σ_1 + (1 + q) σ_2 + σ_3.** -/
theorem twist_sym3 (q : R) (p1 p2 p3 : R × R) :
    FrobJacPair.prodA K q (FrobJacTwistP.negP K [p1, p2, p3]) = K.add (K.add (K.add (K.mul (K.add K.one q) (K.mul (K.add K.one q) (K.add K.one q))) (K.mul (K.mul (K.add K.one q) (K.add K.one q)) (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2)))) (K.mul (K.add K.one q) (K.add (K.add (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.mul (K.add p1.1 p1.2) (K.add p3.1 p3.2))) (K.mul (K.add p2.1 p2.2) (K.add p3.1 p3.2))))) (K.mul (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2)) := by
  show K.mul (K.add (K.add K.one q) (K.neg (K.add (K.neg p1.1) (K.neg p1.2)))) (K.mul (K.add (K.add K.one q) (K.neg (K.add (K.neg p2.1) (K.neg p2.2)))) (K.mul (K.add (K.add K.one q) (K.neg (K.add (K.neg p3.1) (K.neg p3.2)))) K.one)) = K.add (K.add (K.add (K.mul (K.add K.one q) (K.mul (K.add K.one q) (K.add K.one q))) (K.mul (K.mul (K.add K.one q) (K.add K.one q)) (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2)))) (K.mul (K.add K.one q) (K.add (K.add (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.mul (K.add p1.1 p1.2) (K.add p3.1 p3.2))) (K.mul (K.add p2.1 p2.2) (K.add p3.1 p3.2))))) (K.mul (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2))
  lib_ring

end

end FrobJacGenus3Twist

#print axioms FrobJacGenus3Twist.twist_sym3
