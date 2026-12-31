/-
  lang/FrobJacGenus2Q2 — LGL Shimura step E9 (genus 2): the twist and the Jacobian over F_(q^2) through σ_1, σ_2.
  With σ_1 = a_1 + a_2, σ_2 = a_1 a_2 (lang/FrobJacGenus2Sym) and the quadratic twist of lang/FrobJacTwistP:
      #J'(F_q) = (1 + q)^2 + (1 + q) σ_1 + σ_2                                                      (twist_sym)
      #J(F_(q^2)) = ((1 + q)^2 − (1 + q) σ_1 + σ_2) ((1 + q)^2 + (1 + q) σ_1 + σ_2)                (jac_q2_sym)
    twist_sym, jac_q2_sym
  Lean 4 core plus lang/FrobJacGenus2Sym, lang/FrobJacTwistP; proofs by rewriting and lib_ring, no axioms.
-/
import lang.FrobJacGenus2Sym
import lang.FrobJacTwistP

namespace FrobJacGenus2Q2

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **#J'(F_q) = (1 + q)^2 + (1 + q) σ_1 + σ_2.** -/
theorem twist_sym (q : R) (p1 p2 : R × R) :
    FrobJacPair.prodA K q (FrobJacTwistP.negP K [p1, p2]) = K.add (K.add (K.mul (K.add K.one q) (K.add K.one q)) (K.mul (K.add K.one q) (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)))) (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2)) := by
  show K.mul (K.add (K.add K.one q) (K.neg (K.add (K.neg p1.1) (K.neg p1.2))))
      (K.mul (K.add (K.add K.one q) (K.neg (K.add (K.neg p2.1) (K.neg p2.2)))) K.one)
    = K.add (K.add (K.mul (K.add K.one q) (K.add K.one q)) (K.mul (K.add K.one q) (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)))) (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2))
  lib_ring

/-- **#J(F_(q^2)) = #J(F_q) · #J'(F_q) through σ_1, σ_2.** -/
theorem jac_q2_sym (q : R) (p1 p2 : R × R) (h : FrobJacPair.allQ K q [p1, p2]) :
    FrobJacPair.prodP K (FrobJacPairN.powP K 2 [p1, p2]) = K.mul (K.add (K.add (K.mul (K.add K.one q) (K.add K.one q)) (K.neg (K.mul (K.add K.one q) (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2))))) (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2))) (K.add (K.add (K.mul (K.add K.one q) (K.add K.one q)) (K.mul (K.add K.one q) (K.add (K.add p1.1 p1.2) (K.add p2.1 p2.2)))) (K.mul (K.add p1.1 p1.2) (K.add p2.1 p2.2))) := by
  rw [← FrobJacTwistP.twist_prod K [p1, p2], FrobJacPair.jac_pair K q [p1, p2] h,
    FrobJacTwistP.twist_count K q [p1, p2] h, FrobJacGenus2Sym.jac_sym K q p1 p2, twist_sym K q p1 p2]

end

end FrobJacGenus2Q2

#print axioms FrobJacGenus2Q2.twist_sym
#print axioms FrobJacGenus2Q2.jac_q2_sym
