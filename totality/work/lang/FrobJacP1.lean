/-
  lang/FrobJacP1 — LGL Shimura steps E8/E9 (any genus): the zeta numerator at T = 1 is the order of the Jacobian.
  With P(T) = Π (1 − a_i T + q T^2) (lang/FrobJacFE.prodZ) and #J(F_q) = Π (1 + q − a_i) (lang/FrobJacPair.prodA):
      P(1) = Π (1 + q − a_i)                                                                       (p_one)
      P(1) = Π (1 − r_i)(1 − s_i) for paired roots r_i s_i = q                                     (p_one_pair)
      q^g P(U) = P(1) when q U = 1, i.e. #J(F_q) = q^g P(1/q)                                       (fe_one)
    p_one, p_one_pair, fe_one
  Lean 4 core plus lang/FrobJacFE; proofs by structural recursion and lib_ring, no axioms.
-/
import lang.FrobJacFE

namespace FrobJacP1

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **P(1) = Π (1 + q − a_i).** -/
theorem p_one (q : R) : ∀ l : List (R × R), FrobJacFE.prodZ K q K.one l = FrobJacPair.prodA K q l
  | [] => rfl
  | p :: ps => by
    show K.mul (K.add (K.add K.one (K.neg (K.mul (K.add p.1 p.2) K.one))) (K.mul q (K.mul K.one K.one)))
        (FrobJacFE.prodZ K q K.one ps)
      = K.mul (K.add (K.add K.one q) (K.neg (K.add p.1 p.2))) (FrobJacPair.prodA K q ps)
    rw [p_one q ps]
    lib_ring

/-- **P(1) = Π (1 − r_i)(1 − s_i) for paired roots.** -/
theorem p_one_pair (q : R) (l : List (R × R)) (h : FrobJacPair.allQ K q l) :
    FrobJacFE.prodZ K q K.one l = FrobJacPair.prodP K l := by
  rw [p_one K q l, FrobJacPair.jac_pair K q l h]

/-- **q^g P(U) = P(1) when q U = 1.** -/
theorem fe_one (q U : R) (h : K.mul q U = K.one) (l : List (R × R)) :
    K.mul (FrobCountDbl.pw K (K.mul q (K.mul K.one K.one)) l.length) (FrobJacFE.prodZ K q U l)
    = FrobJacPair.prodA K q l := by
  have e : K.mul q (K.mul K.one U) = K.mul q U := by
    lib_ring
  have h' : K.mul q (K.mul K.one U) = K.one := by
    rw [e, h]
  rw [FrobJacFE.fe K q K.one U h' l, p_one K q l]

end

end FrobJacP1

#print axioms FrobJacP1.p_one
#print axioms FrobJacP1.p_one_pair
#print axioms FrobJacP1.fe_one
