/-
  lang/FrobJacDbl — LGL Shimura step E9 (any genus: the Jacobian over the quadratic extension). For a curve of genus g
  with Frobenius roots r_1, …, r_(2g) over F_q, the roots over F_(q^2) are the squares r_i^2 and those of the quadratic
  twist are −r_i. With P(1) = Π (1 − r_i) (lang/FrobZeta2.prodL, #J(F_q) = P(1) by lang/FrobJacG):
      Π (1 − r_i^2) = Π (1 − r_i) · Π (1 − (−r_i))                                                 (jac_dbl)
  i.e. #J(F_(q^2)) = #J(F_q) · #J'(F_q) for the quadratic twist J' (the genus-g form of N_2 = N_1 N_1').
    sqL, negL, jac_dbl
  Lean 4 core plus lang/FrobZeta2; proofs by structural recursion and lib_ring, no axioms.
-/
import lang.FrobZeta2

namespace FrobJacDbl

open DetChain LibRing FrobZeta2

section
variable {R : Type} (K : CRing R)

/-- the squared roots r_i^2. -/
def sqL : List R → List R
  | [] => []
  | r :: rs => K.mul r r :: sqL rs

/-- the roots of the quadratic twist, −r_i. -/
def negL : List R → List R
  | [] => []
  | r :: rs => K.neg r :: negL rs

/-- **#J(F_(q^2)) = #J(F_q) · #J'(F_q).** -/
theorem jac_dbl : ∀ l : List R, prodL K K.one (sqL K l) = K.mul (prodL K K.one l) (prodL K K.one (negL K l))
  | [] => by
    show K.one = K.mul K.one K.one
    lib_ring
  | r :: rs => by
    show K.mul (K.add K.one (K.neg (K.mul r r))) (prodL K K.one (sqL K rs))
      = K.mul (K.mul (K.add K.one (K.neg r)) (prodL K K.one rs)) (K.mul (K.add K.one (K.neg (K.neg r))) (prodL K K.one (negL K rs)))
    rw [jac_dbl rs]
    lib_ring

end

end FrobJacDbl

#print axioms FrobJacDbl.jac_dbl
