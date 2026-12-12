/-
  lang/ShiftPoly — separability and the Trager shift along ring maps (LGL P2d-0, T4, the shifted norm).
  Over a commutative ring R with a zero test:
      A p + u p' = 1 in R[x]  ⇒  coefficientwise A p + u p' ≡ 1,                              (bez_ext)
      and then σ(p)'(r) is a unit at every root r of σ(p), for any ring map σ : R → T,          (sep_map)
      p ≡ p' ⇒ p ∘ q ≡ p' ∘ q,                                                                   (comp_congr)
      σ(p(x − c)) = σ(p)(x − σ(c))   (as lists, Horner composition),                           (map_shift)
  and for a conjugate σ_b : K[y]/(G) → L (lang/QuotEval), σ_b(ι(s) θ) = φ(s) b (sig_shift).
    bez_ext, sep_map, comp_congr, map_shift, sig_shift
  Lean 4 core plus lang/SepUnit, lang/CompMonic, lang/QuotEval; proofs by hand (lib_ring), no axioms.
-/
import lang.SepUnit
import lang.CompMonic
import lang.QuotEval

namespace ShiftPoly

open DetChain
open LibPoly (ev addP mulP)
open LibPolyComp (compP)
open Found.Mot55 (RHom)
open Found.Mot57 (coef Ext ext_refl ext_symm ext_trans)
open Found.Mot58 (addR mulR add_congr mul_congr_r)
open Found.Mot60 (ZTest PolT mk polRing ext_mk)
open HenselPoly (derivP)
open SplitUnit (Unit)
open PolQuotZ (qRing)
open AdjRootZ (iota theta)

section
variable {R : Type} (K : CRing R) (Z : ZTest K)

/-- **a Bezout identity in R[x] holds coefficientwise.** -/
theorem bez_ext (p : List R) (A u : PolT K Z)
    (h : (polRing K Z).add ((polRing K Z).mul A (mk K Z p)) ((polRing K Z).mul u (mk K Z (derivP K p)))
      = (polRing K Z).one) :
    Ext K (addR K (mulR K A.1 p) (mulR K u.1 (derivP K p))) [K.one] := by
  have e : (mk K Z (addR K (mk K Z (mulR K A.1 (mk K Z p).1)).1 (mk K Z (mulR K u.1 (mk K Z (derivP K p)).1)).1)).1
      = (mk K Z [K.one]).1 := congrArg Subtype.val h
  have e' : Ext K (mk K Z (addR K (mk K Z (mulR K A.1 (mk K Z p).1)).1
      (mk K Z (mulR K u.1 (mk K Z (derivP K p)).1)).1)).1 (mk K Z [K.one]).1 := fun i => by rw [e]
  exact ext_trans K _ _ _
    (add_congr K _ _ _ _
      (ext_trans K _ _ _ (mul_congr_r K _ _ (ext_symm K _ _ (ext_mk K Z p)) A.1) (ext_symm K _ _ (ext_mk K Z _)))
      (ext_trans K _ _ _ (mul_congr_r K _ _ (ext_symm K _ _ (ext_mk K Z (derivP K p))) u.1)
        (ext_symm K _ _ (ext_mk K Z _))))
    (ext_trans K _ _ _ (ext_symm K _ _ (ext_mk K Z _)) (ext_trans K _ _ _ e' (ext_mk K Z [K.one])))

/-- **separability survives a ring map: the derivative is a unit at every root.** -/
theorem sep_map (p : List R) (A u : PolT K Z)
    (h : (polRing K Z).add ((polRing K Z).mul A (mk K Z p)) ((polRing K Z).mul u (mk K Z (derivP K p)))
      = (polRing K Z).one)
    {T : Type} (L : CRing T) (σ : RHom K L) (r : T) (hr : ev L (p.map σ.f) r = L.zero) :
    Unit L (ev L (derivP L (p.map σ.f)) r) :=
  SepUnit.sep_unit K L σ p A.1 u.1 (bez_ext K Z p A u h) r hr
end

section
variable {R : Type} (K : CRing R)

/-- **composition respects coefficientwise equality.** -/
theorem comp_congr (q : List R) : ∀ p p' : List R, Ext K p p' → Ext K (compP K q p) (compP K q p')
  | [], p', h => ext_symm K _ _ (CompMonic.comp_zero K q p' (fun i => (h i).symm))
  | _ :: _, [], h => CompMonic.comp_zero K q _ h
  | a :: p, b :: p', h => by
    have hab : a = b := h 0
    have ht : Ext K p p' := fun i => h (i + 1)
    show Ext K (addP K [a] (mulP K q (compP K q p))) (addP K [b] (mulP K q (compP K q p')))
    rw [SplitLast.addP_eq, SplitLast.addP_eq, SplitLast.mulP_eq, SplitLast.mulP_eq, hab]
    exact add_congr K _ _ _ _ (ext_refl K _) (mul_congr_r K _ _ (comp_congr q p p' ht) q)
end

/-- **a ring map carries p(x − c) to σ(p)(x − σ(c)).** -/
theorem map_shift {S T : Type} (K : CRing S) (L : CRing T) (σ : RHom K L) (c : S) (p : List S) :
    (compP K [K.neg c, K.one] p).map σ.f = compP L [L.neg (σ.f c), L.one] (p.map σ.f) := by
  rw [CompMap.map_comp K L σ]
  show compP L [σ.f (K.neg c), σ.f K.one] (p.map σ.f) = _
  rw [σ.neg, σ.one]

/-- **σ_b(ι(s) θ) = φ(s) b.** -/
theorem sig_shift {S B : Type} (K : CRing S) (Z : ZTest K) (L : CRing B) (φ : RHom K L) (h : List S) (b : B)
    (hb : ev L ((h ++ [K.one]).map φ.f) b = L.zero) (s : S) :
    (QuotEval.sigH K Z L φ h b hb).f ((qRing K Z h).mul ((iota K Z h).f s) (theta K Z h)) = L.mul (φ.f s) b := by
  rw [(QuotEval.sigH K Z L φ h b hb).mul]
  show L.mul (QuotEval.sigma K Z L φ h b ((iota K Z h).f s)) (QuotEval.sigma K Z L φ h b (theta K Z h)) = _
  rw [QuotEval.sig_iota K Z L φ h b hb, QuotEval.sig_theta K Z L φ h b hb]

end ShiftPoly

#print axioms ShiftPoly.bez_ext
#print axioms ShiftPoly.sep_map
#print axioms ShiftPoly.comp_congr
#print axioms ShiftPoly.map_shift
#print axioms ShiftPoly.sig_shift
