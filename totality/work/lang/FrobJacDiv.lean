/-
  lang/FrobJacDiv — LGL Shimura step E9 (any genus: #J(F_q) divides #J(F_(q^n)) for every n). For Frobenius roots
  r_1, …, r_(2g) over F_q the roots over F_(q^n) are r_i^n, and with P(1) = Π (1 − r_i) (lang/FrobZeta2.prodL) and the
  geometric sums g_n(x) = 1 + x + ⋯ + x^(n−1) of lang/CountDiv:
      Π (1 − r_i^n) = Π (1 − r_i) · Π g_n(r_i)                                                     (jac_div)
  so #J(F_q) divides #J(F_(q^n)) with the explicit cofactor Π g_n(r_i), the genus-g form of lang/CountDiv.count_div
  (and of lang/FrobJacDbl, lang/FrobJacTri for n = 2, 3).
    powL, cofG, jac_div
  Lean 4 core plus lang/CountDiv, lang/FrobZeta2; proofs by structural recursion and lib_ring, no axioms.
-/
import lang.CountDiv
import lang.FrobZeta2

namespace FrobJacDiv

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- the roots over F_(q^n), r_i^n. -/
def powL (n : Nat) : List R → List R
  | [] => []
  | r :: rs => FrobTrace2.powR K r n :: powL n rs

/-- the cofactor Π g_n(r_i). -/
def cofG (n : Nat) : List R → R
  | [] => K.one
  | r :: rs => K.mul (CountDiv.gS K r n) (cofG n rs)

/-- **#J(F_(q^n)) = #J(F_q) · Π g_n(r_i).** -/
theorem jac_div (n : Nat) : ∀ l : List R,
    FrobZeta2.prodL K K.one (powL K n l) = K.mul (FrobZeta2.prodL K K.one l) (cofG K n l)
  | [] => by
    show K.one = K.mul K.one K.one
    lib_ring
  | r :: rs => by
    show K.mul (K.add K.one (K.neg (FrobTrace2.powR K r n))) (FrobZeta2.prodL K K.one (powL K n rs))
      = K.mul (K.mul (K.add K.one (K.neg r)) (FrobZeta2.prodL K K.one rs)) (K.mul (CountDiv.gS K r n) (cofG K n rs))
    rw [jac_div n rs, CountDiv.geo K r n]
    lib_ring

end

end FrobJacDiv

#print axioms FrobJacDiv.jac_div
