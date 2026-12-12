/-
  lang/DerivCoef — the coefficients of the formal derivative (LGL P2d-0, T4, Tr19d). Over any commutative ring,
  with n̄ = 1 + ⋯ + 1 (n times):
      coef (p′) i = (i + 1)‾ · coef p (i + 1),                                                    (coef_derivP)
  so the derivative respects coefficient equality and trimming:
      Ext p q ⇒ Ext p′ q′,   mk ((mk l)′) = mk (l′).                                              (deriv_ext, mk_deriv)
    nat1, coef_derivP, deriv_ext, mk_deriv
  Lean 4 core plus lang/SplitLast; proofs by hand (lib_ring), no axioms.
-/
import lang.SplitLast

namespace DerivCoef

open DetChain
open Found.Mot57 (coef Ext)
open Found.Mot58 (coef_add)
open Found.Mot60 (ZTest mk mk_eq ext_mk)
open HenselPoly (derivP)

variable {R : Type} (K : CRing R)

/-- n̄ = 1 + ⋯ + 1. -/
def nat1 : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (nat1 n) K.one

/-- **coef (p′) i = (i + 1)‾ · coef p (i + 1).** -/
theorem coef_derivP : ∀ (p : List R) (i : Nat), coef K (derivP K p) i = K.mul (nat1 K (i + 1)) (coef K p (i + 1))
  | [], i => by
    show K.zero = K.mul (nat1 K (i + 1)) K.zero
    lib_ring
  | c :: p, 0 => by
    show coef K (LibPoly.addP K p (K.zero :: derivP K p)) 0 = K.mul (K.add K.zero K.one) (coef K p 0)
    rw [SplitLast.addP_eq, coef_add]
    show K.add (coef K p 0) K.zero = K.mul (K.add K.zero K.one) (coef K p 0)
    lib_ring
  | c :: p, j + 1 => by
    show coef K (LibPoly.addP K p (K.zero :: derivP K p)) (j + 1)
      = K.mul (K.add (nat1 K (j + 1)) K.one) (coef K p (j + 1))
    rw [SplitLast.addP_eq, coef_add]
    show K.add (coef K p (j + 1)) (coef K (derivP K p) j) = _
    rw [coef_derivP p j]
    lib_ring

/-- **the derivative respects coefficient equality.** -/
theorem deriv_ext (p q : List R) (h : Ext K p q) : Ext K (derivP K p) (derivP K q) := fun i => by
  rw [coef_derivP, coef_derivP, h (i + 1)]

theorem mk_deriv (Z : ZTest K) (l : List R) : mk K Z (derivP K (mk K Z l).1) = mk K Z (derivP K l) :=
  mk_eq K Z _ _ (deriv_ext K _ _ (ext_mk K Z l))

end DerivCoef

#print axioms DerivCoef.nat1
#print axioms DerivCoef.coef_derivP
#print axioms DerivCoef.deriv_ext
#print axioms DerivCoef.mk_deriv
