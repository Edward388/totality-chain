/-
  lang/FrobJacGenus3Q2 — LGL Shimura step E9 (genus 3): the Jacobian over F_(q^2) through σ_1, σ_2, σ_3:
      #J(F_(q^2)) = ((1 + q)^3 − (1 + q)^2 σ_1 + (1 + q) σ_2 − σ_3) ((1 + q)^3 + (1 + q)^2 σ_1 + (1 + q) σ_2 + σ_3)   (jac_q2_sym3)
  i.e. #J(F_(q^2)) = #J(F_q) · #J'(F_q) (lang/FrobJacGenus3Sym, lang/FrobJacGenus3Twist, lang/FrobJacTwistP).
    jac_q2_sym3
  Lean 4 core plus lang/FrobJacGenus3Sym, lang/FrobJacGenus3Twist; proofs by rewriting, no axioms.
-/
import lang.FrobJacGenus3Sym
import lang.FrobJacGenus3Twist

namespace FrobJacGenus3Q2

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **#J(F_(q^2)) = #J · #J' through σ_1, σ_2, σ_3.** -/
theorem jac_q2_sym3 (q : R) (p1 p2 p3 : R × R) (h : FrobJacPair.allQ K q [p1, p2, p3]) :
    FrobJacPair.prodP K (FrobJacPairN.powP K 2 [p1, p2, p3]) = K.mul (K.add (K.add (K.add (K.mul (K.add K.one q) (K.mul (K.add K.one q) (K.add K.one q))) (K.neg (K.mul (K.mul (K.add K.one q) (K.add K.one q)) (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2))))) (K.mul (K.add K.one q) (K.add (K.add (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.mul (K.add p1.1 p1.2) (K.add p3.1 p3.2))) (K.mul (K.add p2.1 p2.2) (K.add p3.1 p3.2))))) (K.neg (K.mul (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2)))) (K.add (K.add (K.add (K.mul (K.add K.one q) (K.mul (K.add K.one q) (K.add K.one q))) (K.mul (K.mul (K.add K.one q) (K.add K.one q)) (K.add (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2)))) (K.mul (K.add K.one q) (K.add (K.add (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.mul (K.add p1.1 p1.2) (K.add p3.1 p3.2))) (K.mul (K.add p2.1 p2.2) (K.add p3.1 p3.2))))) (K.mul (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)) (K.add p3.1 p3.2))) := by
  rw [← FrobJacTwistP.twist_prod K [p1, p2, p3], FrobJacPair.jac_pair K q [p1, p2, p3] h,
    FrobJacTwistP.twist_count K q [p1, p2, p3] h, FrobJacGenus3Sym.jac_sym3 K q p1 p2 p3,
    FrobJacGenus3Twist.twist_sym3 K q p1 p2 p3]

end

end FrobJacGenus3Q2

#print axioms FrobJacGenus3Q2.jac_q2_sym3
