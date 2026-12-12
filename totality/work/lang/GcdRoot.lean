/-
  lang/GcdRoot — common roots and the Bezout gcd (TowerExists step T4, primitive element). Over a field F
  (lang/ResEuclid.FieldT) with a ring map φ : F → T (found/Mot55.RHom) and s ∈ T:
    common_root   if a p + b q = d in F[x] and p(s) = q(s) = 0, then d(s) = 0;
    lin_root      if moreover d = e0 + e1 x with e1 ≠ 0, then s = φ(−e0/e1);
    gcd_root      the same for the gcd d of lang/ResEuclid.xg.
  In the primitive element γ = α + cβ (F = K(γ), p = minimal polynomial of β, q(x) = f(γ − c x)) a linear gcd gives
  β ∈ K(γ), hence α = γ − cβ ∈ K(γ).
  Lean 4 core plus lang/FactorRoot and lang/ResEuclid; proofs by hand (lib_ring), no axioms.
-/
import lang.FactorRoot
import lang.ResEuclid

namespace GcdRoot

open DetChain LibRing
open LibPoly (ev)
open Found.Mot55 (RHom)
open Found.Mot60 (ZTest PolT mk polRing)
open ResEuclid (FieldT xg xg_bezout)
open FactorRoot (EV EV_add EV_mul EV_mk)

section
variable {R T : Type} (K : CRing R) (L : CRing T) (φ : RHom K L) (Z : ZTest K) (s : T)

/-- **a common root is a root of the Bezout combination**. -/
theorem common_root (a b d : PolT K Z) (p q : List R)
    (hB : (polRing K Z).add ((polRing K Z).mul a (mk K Z p)) ((polRing K Z).mul b (mk K Z q)) = d)
    (hp : ev L (p.map φ.f) s = L.zero) (hq : ev L (q.map φ.f) s = L.zero) : EV K L φ Z s d = L.zero := by
  rw [← hB, EV_add, EV_mul, EV_mul, EV_mk, EV_mk, hp, hq]
  lib_ring

end

section
variable {R T : Type} (K : CRing R) (L : CRing T) (φ : RHom K L) (F : FieldT K) (s : T)

/-- **a linear root determines s**: d = e0 + e1 x, e1 ≠ 0, d(s) = 0 ⇒ s = φ(−e0/e1). -/
theorem lin_root (e0 e1 : R) (he : F.Z.isZ e1 = false) (h : EV K L φ F.Z s (mk K F.Z [e0, e1]) = L.zero) :
    s = φ.f (K.neg (K.mul (F.inv e1) e0)) := by
  rw [EV_mk] at h
  have h0 : L.add (φ.f e0) (L.mul s (L.add (φ.f e1) (L.mul s L.zero))) = L.zero := h
  have hi : L.mul (φ.f (F.inv e1)) (φ.f e1) = L.one := by
    rw [← φ.mul, F.inv_mul e1 he, φ.one]
  rw [φ.neg, φ.mul]
  calc s = L.mul (L.mul (φ.f (F.inv e1)) (φ.f e1)) s := by rw [hi]; lib_ring
    _ = L.add (L.neg (L.mul (φ.f (F.inv e1)) (φ.f e0)))
          (L.mul (φ.f (F.inv e1)) (L.add (φ.f e0) (L.mul s (L.add (φ.f e1) (L.mul s L.zero))))) := by lib_ring
    _ = _ := by rw [h0]; lib_ring

/-- **the gcd of lang/ResEuclid determines a common root** when it is linear. -/
theorem gcd_root (n : Nat) (p q : List R) (e0 e1 : R) (he : F.Z.isZ e1 = false)
    (hd : (xg K F n p q).2.2 = mk K F.Z [e0, e1])
    (hp : ev L (p.map φ.f) s = L.zero) (hq : ev L (q.map φ.f) s = L.zero) :
    s = φ.f (K.neg (K.mul (F.inv e1) e0)) :=
  lin_root K L φ F s e0 e1 he (hd ▸ common_root K L φ F.Z s _ _ _ p q (xg_bezout K F n p q) hp hq)

end

end GcdRoot

#print axioms GcdRoot.common_root
#print axioms GcdRoot.lin_root
#print axioms GcdRoot.gcd_root
