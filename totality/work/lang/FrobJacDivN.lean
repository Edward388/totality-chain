/-
  lang/FrobJacDivN — LGL Shimura step E9 (any genus: #J(F_(q^m)) divides #J(F_(q^(mn)))). With the roots r_i^m over
  F_(q^m) (lang/FrobJacDiv.powL) and the geometric cofactor of lang/FrobJacDiv:
      (x^m)^n = x^(m n)                                                                             (pw_pow, powR_pow)
      the roots over F_(q^(mn)) are the n-th powers of those over F_(q^m)                          (powL_powL)
      #J(F_(q^(mn))) = #J(F_(q^m)) · Π g_n(r_i^m)                                                   (jac_div_mn)
  so the point counts of the Jacobian are a divisibility chain along the divisibility of the degrees; m = 1 is
  lang/FrobJacDiv.
    pw_pow, powR_pow, powL_powL, jac_div_mn
  Lean 4 core plus lang/FrobJacDiv, lang/FrobCountDblTr; proofs by structural recursion and lib_ring, no axioms.
-/
import lang.FrobJacDiv
import lang.FrobCountDblTr

namespace FrobJacDivN

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **(x^m)^n = x^(m n)** for the power of lang/FrobCountDbl. -/
theorem pw_pow (x : R) (m : Nat) : ∀ n, FrobCountDbl.pw K (FrobCountDbl.pw K x m) n = FrobCountDbl.pw K x (m * n)
  | 0 => rfl
  | n + 1 => by
    show K.mul (FrobCountDbl.pw K x m) (FrobCountDbl.pw K (FrobCountDbl.pw K x m) n) = FrobCountDbl.pw K x (m * n + m)
    rw [pw_pow x m n, FrobCountDbl.pw_add K x (m * n) m]
    lib_ring

/-- **(x^m)^n = x^(m n)** for the power of lang/FrobTrace2. -/
theorem powR_pow (x : R) (m n : Nat) :
    FrobTrace2.powR K (FrobTrace2.powR K x m) n = FrobTrace2.powR K x (m * n) := by
  rw [← FrobCountDblTr.pw_powR K x m, ← FrobCountDblTr.pw_powR K (FrobCountDbl.pw K x m) n,
    ← FrobCountDblTr.pw_powR K x (m * n)]
  exact pw_pow K x m n

/-- **The roots over F_(q^(mn)) are the n-th powers of those over F_(q^m).** -/
theorem powL_powL (m n : Nat) : ∀ l : List R,
    FrobJacDiv.powL K n (FrobJacDiv.powL K m l) = FrobJacDiv.powL K (m * n) l
  | [] => rfl
  | r :: rs => by
    show FrobTrace2.powR K (FrobTrace2.powR K r m) n :: FrobJacDiv.powL K n (FrobJacDiv.powL K m rs)
      = FrobTrace2.powR K r (m * n) :: FrobJacDiv.powL K (m * n) rs
    rw [powL_powL m n rs, powR_pow K r m n]

/-- **#J(F_(q^(mn))) = #J(F_(q^m)) · Π g_n(r_i^m).** -/
theorem jac_div_mn (m n : Nat) (l : List R) :
    FrobZeta2.prodL K K.one (FrobJacDiv.powL K (m * n) l)
    = K.mul (FrobZeta2.prodL K K.one (FrobJacDiv.powL K m l)) (FrobJacDiv.cofG K n (FrobJacDiv.powL K m l)) := by
  rw [← powL_powL K m n l]
  exact FrobJacDiv.jac_div K n (FrobJacDiv.powL K m l)

end

end FrobJacDivN

#print axioms FrobJacDivN.pw_pow
#print axioms FrobJacDivN.powR_pow
#print axioms FrobJacDivN.powL_powL
#print axioms FrobJacDivN.jac_div_mn
