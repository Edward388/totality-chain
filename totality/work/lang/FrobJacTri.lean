/-
  lang/FrobJacTri — LGL Shimura step E9 (any genus: the Jacobian over the cubic extension). For Frobenius roots
  r_1, …, r_(2g) over F_q the roots over F_(q^3) are r_i^3, and with P(1) = Π (1 − r_i) (lang/FrobZeta2.prodL):
      Π (1 − r_i^3) = Π (1 − r_i) · Π (1 + r_i + r_i^2)                                             (jac_tri)
  so #J(F_q) divides #J(F_(q^3)) with the explicit cofactor Π (1 + r_i + r_i^2) (genus-g form of lang/FrobCount3).
    cubL, cof3, jac_tri
  Lean 4 core plus lang/FrobZeta2; proofs by structural recursion and lib_ring, no axioms.
-/
import lang.FrobZeta2

namespace FrobJacTri

open DetChain LibRing FrobZeta2

section
variable {R : Type} (K : CRing R)

/-- the cubed roots r_i^3. -/
def cubL : List R → List R
  | [] => []
  | r :: rs => K.mul r (K.mul r r) :: cubL rs

/-- the cofactor Π (1 + r_i + r_i^2). -/
def cof3 : List R → R
  | [] => K.one
  | r :: rs => K.mul (K.add (K.add K.one r) (K.mul r r)) (cof3 rs)

/-- **#J(F_(q^3)) = #J(F_q) · Π (1 + r_i + r_i^2).** -/
theorem jac_tri : ∀ l : List R, prodL K K.one (cubL K l) = K.mul (prodL K K.one l) (cof3 K l)
  | [] => by
    show K.one = K.mul K.one K.one
    lib_ring
  | r :: rs => by
    show K.mul (K.add K.one (K.neg (K.mul r (K.mul r r)))) (prodL K K.one (cubL K rs))
      = K.mul (K.mul (K.add K.one (K.neg r)) (prodL K K.one rs)) (K.mul (K.add (K.add K.one r) (K.mul r r)) (cof3 K rs))
    rw [jac_tri rs]
    lib_ring

end

end FrobJacTri

#print axioms FrobJacTri.jac_tri
