/-
  lang/FrobJacTriN — LGL Shimura step E9 (any genus, every n: the Jacobian over F_(q^(3n))). With the roots r_i^n
  over F_(q^n) (lang/FrobJacDiv.powL) and the cubes and cofactor of lang/FrobJacTri:
      x^(n+n+n) = x^n (x^n x^n)                                                                     (powR_tri)
      the roots over F_(q^(3n)) are the cubes of those over F_(q^n)                                (cub_powL)
      #J(F_(q^(3n))) = #J(F_(q^n)) · Π (1 + r_i^n + r_i^(2n))                                      (jac_tri_n)
  so #J(F_(q^n)) divides #J(F_(q^(3n))) with an explicit cofactor; n = 1 is lang/FrobJacTri.
    powR_tri, cub_powL, jac_tri_n
  Lean 4 core plus lang/FrobJacTri, lang/FrobJacDiv, lang/FrobCountDblTr; proofs by structural recursion, no axioms.
-/
import lang.FrobJacTri
import lang.FrobJacDiv
import lang.FrobCountDblTr

namespace FrobJacTriN

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **x^(n+n+n) = x^n · (x^n · x^n).** -/
theorem powR_tri (x : R) (n : Nat) : FrobTrace2.powR K x (n + n + n)
    = K.mul (FrobTrace2.powR K x n) (K.mul (FrobTrace2.powR K x n) (FrobTrace2.powR K x n)) := by
  rw [← FrobCountDblTr.pw_powR K x (n + n + n), ← FrobCountDblTr.pw_powR K x n,
    FrobCountDbl.pw_add K x (n + n) n, FrobCountDbl.pw_add K x n n]
  lib_ring

/-- **The roots over F_(q^(3n)) are the cubes of those over F_(q^n).** -/
theorem cub_powL (n : Nat) : ∀ l : List R, FrobJacTri.cubL K (FrobJacDiv.powL K n l) = FrobJacDiv.powL K (n + n + n) l
  | [] => rfl
  | r :: rs => by
    show K.mul (FrobTrace2.powR K r n) (K.mul (FrobTrace2.powR K r n) (FrobTrace2.powR K r n))
        :: FrobJacTri.cubL K (FrobJacDiv.powL K n rs)
      = FrobTrace2.powR K r (n + n + n) :: FrobJacDiv.powL K (n + n + n) rs
    rw [cub_powL n rs, powR_tri K r n]

/-- **#J(F_(q^(3n))) = #J(F_(q^n)) · Π (1 + r_i^n + r_i^(2n)).** -/
theorem jac_tri_n (n : Nat) (l : List R) :
    FrobZeta2.prodL K K.one (FrobJacDiv.powL K (n + n + n) l)
    = K.mul (FrobZeta2.prodL K K.one (FrobJacDiv.powL K n l)) (FrobJacTri.cof3 K (FrobJacDiv.powL K n l)) := by
  rw [← cub_powL K n l]
  exact FrobJacTri.jac_tri K (FrobJacDiv.powL K n l)

end

end FrobJacTriN

#print axioms FrobJacTriN.powR_tri
#print axioms FrobJacTriN.cub_powL
#print axioms FrobJacTriN.jac_tri_n
