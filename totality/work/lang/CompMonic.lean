/-
  lang/CompMonic — composition with a monic linear polynomial keeps monic of exact degree (LGL P2d-0, T4, the
  degree of the shifted norm). Over any commutative ring, for the Horner composition compP of lib/PolyComp:
      p ≡ 0 ⇒ p ∘ q ≡ 0,                                                                         (comp_zero)
      MonicD q 1, MonicD p e ⇒ MonicD (p ∘ q) e,                                                 (comp_monic)
  and a ring map keeps monic of exact degree (map_monic).
    coef_addP_succ, comp_zero, comp_monic, map_monic
  Lean 4 core plus lang/MonicD, lang/SplitLast, lang/CompMap; proofs by hand (lib_ring), no axioms.
-/
import lang.MonicD
import lang.SplitLast
import lang.CompMap

namespace CompMonic

open DetChain
open LibPoly (addP mulP)
open LibPolyComp (compP)
open Found.Mot55 (RHom)
open Found.Mot57 (coef Ext ext_refl ext_symm ext_trans)
open Found.Mot58 (addR mulR coef_add mul_zero_l)
open Found.Mot59 (mul_comm')
open MonicD (MonicD monic_ext one_monic mul_monic)

section
variable {R : Type} (K : CRing R)

/-- adding a constant does not change the higher coefficients. -/
theorem coef_addP_succ (c : R) (r : List R) (i : Nat) : coef K (addP K [c] r) (i + 1) = coef K r (i + 1) := by
  rw [SplitLast.addP_eq, coef_add]
  show K.add K.zero (coef K r (i + 1)) = coef K r (i + 1)
  exact K.zero_add _

/-- **the zero polynomial composed with anything is zero.** -/
theorem comp_zero (q : List R) : ∀ p : List R, Ext K p [] → Ext K (compP K q p) []
  | [], _ => ext_refl K []
  | c :: p, h => fun i => by
    have hc : c = K.zero := h 0
    have hm : Ext K (mulR K q (compP K q p)) [] :=
      ext_trans K _ _ _ (mul_comm' K q (compP K q p))
        (mul_zero_l K q (compP K q p) (comp_zero q p (fun j => h (j + 1))))
    show coef K (addP K [c] (mulP K q (compP K q p))) i = K.zero
    rw [SplitLast.addP_eq, coef_add, SplitLast.mulP_eq, hm i, hc]
    cases i with
    | zero =>
      show K.add K.zero K.zero = K.zero
      exact K.zero_add _
    | succ j =>
      show K.add K.zero K.zero = K.zero
      exact K.zero_add _

/-- **composition with a monic linear polynomial keeps monic of exact degree.** -/
theorem comp_monic (q : List R) (hq : MonicD K q 1) : ∀ (e : Nat) (p : List R), MonicD K p e →
    MonicD K (compP K q p) e
  | _, [], hp => hp
  | 0, c :: p, hp => by
    have hc : c = K.one := hp.1
    have hz : Ext K p [] := fun j => hp.2 (j + 1) (Nat.zero_lt_succ j)
    have hm : Ext K (mulR K q (compP K q p)) [] :=
      ext_trans K _ _ _ (mul_comm' K q (compP K q p)) (mul_zero_l K q (compP K q p) (comp_zero K q p hz))
    have ex : Ext K (compP K q (c :: p)) [K.one] := fun i => by
      show coef K (addP K [c] (mulP K q (compP K q p))) i = coef K [K.one] i
      rw [SplitLast.addP_eq, coef_add, SplitLast.mulP_eq, hm i, hc]
      show K.add (coef K [K.one] i) K.zero = coef K [K.one] i
      rw [K.add_comm, K.zero_add]
    exact monic_ext K _ _ 0 (ext_symm K _ _ ex) (one_monic K)
  | e + 1, c :: p, hp => by
    have ih := comp_monic q hq e p ⟨hp.1, fun i hi => hp.2 (i + 1) (Nat.succ_lt_succ hi)⟩
    have hm : MonicD K (mulR K q (compP K q p)) (e + 1) :=
      monic_ext K _ _ (e + 1) (mul_comm' K (compP K q p) q) (mul_monic K q 1 hq e (compP K q p) ih)
    refine ⟨?_, fun i hi => ?_⟩
    · show coef K (addP K [c] (mulP K q (compP K q p))) (e + 1) = K.one
      rw [coef_addP_succ, SplitLast.mulP_eq]
      exact hm.1
    · cases i with
      | zero => exact absurd hi (Nat.not_lt_zero _)
      | succ j =>
        show coef K (addP K [c] (mulP K q (compP K q p))) (j + 1) = K.zero
        rw [coef_addP_succ, SplitLast.mulP_eq]
        exact hm.2 (j + 1) hi
end

/-- **a ring map keeps monic of exact degree.** -/
theorem map_monic {S T : Type} (K : CRing S) (L : CRing T) (φ : RHom K L) (p : List S) (e : Nat) (h : MonicD K p e) :
    MonicD L (p.map φ.f) e :=
  ⟨(FactorRoot.coef_mapH K L φ p e).trans ((congrArg φ.f h.1).trans φ.one),
   fun i hi => (FactorRoot.coef_mapH K L φ p i).trans ((congrArg φ.f (h.2 i hi)).trans φ.zero)⟩

end CompMonic

#print axioms CompMonic.coef_addP_succ
#print axioms CompMonic.comp_zero
#print axioms CompMonic.comp_monic
#print axioms CompMonic.map_monic
