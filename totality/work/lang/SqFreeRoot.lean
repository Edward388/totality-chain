/-
  lang/SqFreeRoot — a separable polynomial has no square factor with a root (LGL P2d-0, T4, Tr19). Let φ : K → L
  be a ring map with 1 ≠ 0 in L, p separable over K (a p + c p' = 1 coefficientwise) and p = H H Q
  coefficientwise. If φ(H) has a root r in L, then
      p(r) = 0  and  p'(r) = 2 H(r) H'(r) Q(r) + H(r)² Q'(r) = 0,
  while p'(r) is a unit (lang/SepUnit): a contradiction.                                       (sq_root_false)
    ev_sq_zero, der_sq_zero, sq_root_false
  Lean 4 core plus lang/SplitLast, lang/DerMul and lang/DerivEv; proofs by hand (lib_ring), no axioms.
-/
import lang.SplitLast
import lang.DerMul
import lang.DerivEv

namespace SqFreeRoot

open DetChain
open LibPoly (ev mulP ev_mulP)
open Found.Mot55 (RHom)
open Found.Mot57 (Ext ext_trans)
open Found.Mot58 (addR mulR mul_congr_l)
open HenselPoly (derivP)
open SplitUnit (Unit)

section
variable {T : Type} (L : CRing T)

/-- (A A B)(r) = 0 when A(r) = 0. -/
theorem ev_sq_zero (A B : List T) (r : T) (hA : ev L A r = L.zero) :
    ev L (mulP L (mulP L A A) B) r = L.zero := by
  rw [ev_mulP, ev_mulP, hA]
  lib_ring

/-- (A A B)'(r) = 0 when A(r) = 0. -/
theorem der_sq_zero (A B : List T) (r : T) (hA : ev L A r = L.zero) :
    ev L (derivP L (mulP L (mulP L A A) B)) r = L.zero := by
  rw [DerMul.der_mulP, DerMul.der_mulP, ev_mulP, hA]
  lib_ring
end

/-- **a separable p has no factor H² with a root of H.** -/
theorem sq_root_false {S T : Type} (K : CRing S) (L : CRing T) (φ : RHom K L) (h10 : L.one = L.zero → False)
    (p a c : List S) (hB : Ext K (addR K (mulR K a p) (mulR K c (derivP K p))) [K.one])
    (H Q : List S) (hp : Ext K p (mulR K (mulR K H H) Q))
    (r : T) (hr : ev L (H.map φ.f) r = L.zero) : False := by
  have ep : Ext L (p.map φ.f) (mulP L (mulP L (H.map φ.f) (H.map φ.f)) (Q.map φ.f)) := by
    rw [SplitLast.mulP_eq, SplitLast.mulP_eq]
    exact ext_trans L _ _ _ (FactorRoot.map_ext K L φ _ _ hp)
      (ext_trans L _ _ _ (FactorRoot.map_mulR K L φ Q (mulR K H H))
        (mul_congr_l L _ _ _ (FactorRoot.map_mulR K L φ H H)))
  have h0 : ev L (p.map φ.f) r = L.zero :=
    (RootScale.ev_ext L r _ _ ep).trans (ev_sq_zero L _ _ r hr)
  cases SepUnit.sep_unit K L φ p a c hB r h0 with
  | intro w hw =>
    rw [DerivEv.der_ext L r _ _ ep, der_sq_zero L _ _ r hr] at hw
    have e : L.mul L.zero w = L.zero := by lib_ring
    rw [e] at hw
    exact h10 hw.symm

end SqFreeRoot

#print axioms SqFreeRoot.ev_sq_zero
#print axioms SqFreeRoot.der_sq_zero
#print axioms SqFreeRoot.sq_root_false
