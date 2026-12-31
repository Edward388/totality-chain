/-
  lang/FrobJacDblN — LGL Shimura step E9 (any genus, every n: the Jacobian over F_(q^(2n))). With the roots r_i^n
  over F_(q^n) (lang/FrobJacDiv.powL) and the squares and twists of lang/FrobJacDbl:
      x^(n+n) = x^n x^n                                                                             (powR_dbl)
      the roots over F_(q^(2n)) are the squares of those over F_(q^n)                              (sq_powL)
      #J(F_(q^(2n))) = #J(F_(q^n)) · #J'(F_(q^n))                                                   (jac_dbl_n)
  for the quadratic twist J' over F_(q^n) (roots −r_i^n); n = 1 is lang/FrobJacDbl.
    powR_dbl, sq_powL, jac_dbl_n
  Lean 4 core plus lang/FrobJacDbl, lang/FrobJacDiv, lang/FrobCountDblTr; proofs by structural recursion, no axioms.
-/
import lang.FrobJacDbl
import lang.FrobJacDiv
import lang.FrobCountDblTr

namespace FrobJacDblN

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **x^(n+n) = x^n · x^n.** -/
theorem powR_dbl (x : R) (n : Nat) : FrobTrace2.powR K x (n + n) = K.mul (FrobTrace2.powR K x n) (FrobTrace2.powR K x n) := by
  rw [← FrobCountDblTr.pw_powR K x (n + n), ← FrobCountDblTr.pw_powR K x n]
  exact FrobCountDbl.pw_add K x n n

/-- **The roots over F_(q^(2n)) are the squares of those over F_(q^n).** -/
theorem sq_powL (n : Nat) : ∀ l : List R, FrobJacDbl.sqL K (FrobJacDiv.powL K n l) = FrobJacDiv.powL K (n + n) l
  | [] => rfl
  | r :: rs => by
    show K.mul (FrobTrace2.powR K r n) (FrobTrace2.powR K r n) :: FrobJacDbl.sqL K (FrobJacDiv.powL K n rs)
      = FrobTrace2.powR K r (n + n) :: FrobJacDiv.powL K (n + n) rs
    rw [sq_powL n rs, powR_dbl K r n]

/-- **#J(F_(q^(2n))) = #J(F_(q^n)) · #J'(F_(q^n)).** -/
theorem jac_dbl_n (n : Nat) (l : List R) :
    FrobZeta2.prodL K K.one (FrobJacDiv.powL K (n + n) l)
    = K.mul (FrobZeta2.prodL K K.one (FrobJacDiv.powL K n l))
        (FrobZeta2.prodL K K.one (FrobJacDbl.negL K (FrobJacDiv.powL K n l))) := by
  rw [← sq_powL K n l]
  exact FrobJacDbl.jac_dbl K (FrobJacDiv.powL K n l)

end

end FrobJacDblN

#print axioms FrobJacDblN.powR_dbl
#print axioms FrobJacDblN.sq_powL
#print axioms FrobJacDblN.jac_dbl_n
