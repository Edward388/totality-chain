/-
  lang/DerProd — the product rule for the formal derivative as an identity in polRing, and separability along ring
  maps and to cofactors (LGL P2d-0, T4, Tr20b: splitting fields). Over a commutative ring with a zero test:
      (p q)′ = p′ q + p q′,                                                                       (der_mul)
  Sep p (A p + u p′ = 1 for some lists A, u) passes to q when p = l q, and along a ring map.     (sep_factor, sep_map)
    der_add, der_scal, mk_zero_cons, mk_der_cons, der_mul, Sep, sep_factor, sep_map
  Lean 4 core plus lang/DerivCoef, lang/CompHom and lang/SepUnit; proofs by hand (lib_ring), no axioms.
-/
import lang.DerivCoef
import lang.CompHom
import lang.SepUnit

namespace DerProd

open DetChain
open LibPoly (addP)
open Found.Mot55 (RHom)
open Found.Mot57 (coef Ext ext_trans ext_symm)
open Found.Mot58 (addR scal mulR coef_add coef_scal)
open Found.Mot60 (ZTest PolT mk polRing mk_eq mk_val)
open HenselDeg (mk_add mk_mul ext_of_mk)
open HenselPoly (derivP)
open DerivCoef (coef_derivP deriv_ext)
open FactorRoot (map_addR map_mulR map_ext)

section Gen
variable {R : Type} (K : CRing R)

theorem der_add (a b : List R) : Ext K (derivP K (addR K a b)) (addR K (derivP K a) (derivP K b)) := fun i => by
  rw [coef_derivP, coef_add, coef_add, coef_derivP, coef_derivP]
  lib_ring

theorem der_scal (c : R) (q : List R) : Ext K (derivP K (scal K c q)) (scal K c (derivP K q)) := fun i => by
  rw [coef_derivP, coef_scal, coef_scal, coef_derivP]
  lib_ring

variable (Z : ZTest K)

theorem mk_zero_cons (X : List R) :
    mk K Z (K.zero :: X) = (polRing K Z).mul (mk K Z [K.zero, K.one]) (mk K Z X) := by
  rw [CompHom.mk_cons K Z K.zero X, CompHom.zero_single]
  lib_ring

theorem mk_der_cons (c : R) (p : List R) :
    mk K Z (derivP K (c :: p)) = (polRing K Z).add (mk K Z p) ((polRing K Z).mul (mk K Z [K.zero, K.one]) (mk K Z (derivP K p))) := by
  show mk K Z (addP K p (K.zero :: derivP K p)) = _
  rw [SplitLast.addP_eq, mk_add, mk_zero_cons]

/-- **(p q)′ = p′ q + p q′.** -/
theorem der_mul (q : List R) : ∀ p : List R,
    mk K Z (derivP K (mulR K p q)) = (polRing K Z).add ((polRing K Z).mul (mk K Z (derivP K p)) (mk K Z q))
      ((polRing K Z).mul (mk K Z p) (mk K Z (derivP K q)))
  | [] => by
    have e0 : mk K Z [] = (polRing K Z).zero := mk_val K Z (polRing K Z).zero
    show mk K Z [] = (polRing K Z).add ((polRing K Z).mul (mk K Z []) (mk K Z q)) ((polRing K Z).mul (mk K Z []) (mk K Z (derivP K q)))
    rw [e0]
    lib_ring
  | c :: p => by
    show mk K Z (derivP K (addR K (scal K c q) (K.zero :: mulR K p q))) = _
    rw [mk_eq K Z _ _ (der_add K _ _), mk_add, mk_eq K Z _ _ (der_scal K c q), mk_der_cons K Z K.zero (mulR K p q),
      der_mul q p, CompHom.mk_cons K Z c p, mk_der_cons K Z c p, HenselDeg.mk_scal, mk_mul]
    lib_ring

/-- separable: A p + u p′ = 1. -/
def Sep (p : List R) : Prop :=
  Exists fun A : List R => Exists fun u : List R => Ext K (addR K (mulR K A p) (mulR K u (derivP K p))) [K.one]

/-- **p = l q, p separable ⇒ q separable.** -/
theorem sep_factor (p l q : List R) (hp : Sep K p) (h : mk K Z p = (polRing K Z).mul (mk K Z l) (mk K Z q)) :
    Sep K q := by
  obtain ⟨A, u, hA⟩ := hp
  have hpe : Ext K p (mulR K l q) := ext_of_mk K Z _ _ (h.trans (mk_mul K Z l q).symm)
  have hd : mk K Z (derivP K p) = mk K Z (derivP K (mulR K l q)) := mk_eq K Z _ _ (deriv_ext K _ _ hpe)
  refine ⟨addR K (mulR K A l) (mulR K u (derivP K l)), mulR K u l, ext_of_mk K Z _ _ ?_⟩
  have h1 := mk_eq K Z _ _ hA
  rw [mk_add, mk_mul, mk_mul, hd, der_mul, h] at h1
  rw [mk_add, mk_mul, mk_mul, mk_add, mk_mul, mk_mul, mk_mul]
  refine Eq.trans ?_ h1
  lib_ring

end Gen

/-- **separability passes along a ring map.** -/
theorem sep_map {S T : Type} (K : CRing S) (L : CRing T) (φ : RHom K L) (p : List S) (hp : Sep K p) :
    Sep L (p.map φ.f) := by
  obtain ⟨A, u, hA⟩ := hp
  refine ⟨A.map φ.f, u.map φ.f, ?_⟩
  have h1 := map_ext K L φ _ _ hA
  rw [SepUnit.derivP_map K L φ]
  refine ext_trans L _ _ _ (ext_symm L _ _ ?_) (ext_trans L _ _ _ h1 (fun i => ?_))
  · exact ext_trans L _ _ _ (map_addR K L φ _ _) (Found.Mot58.add_congr L _ _ _ _ (map_mulR K L φ p A)
      (map_mulR K L φ (derivP K p) u))
  · show coef L [φ.f K.one] i = coef L [L.one] i
    rw [φ.one]

end DerProd

#print axioms DerProd.der_add
#print axioms DerProd.der_scal
#print axioms DerProd.mk_zero_cons
#print axioms DerProd.mk_der_cons
#print axioms DerProd.der_mul
#print axioms DerProd.Sep
#print axioms DerProd.sep_factor
#print axioms DerProd.sep_map
