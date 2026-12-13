/-
  bsd/PowNz.lean — BSD goal T39F-E1c-4 (nonzero scale factors): over K = ℚ[t]/(g), g irreducible (NF g), if t and u
  are nonzero canonical elements then 1, every power t^d and the scale factor s = t^d₁ u^d₂ of bsd/ValScale are
  nonzero (bsd/KDom.dom on the powers read in kRing, bsd/KEval.pow_val).
    kone_nz     1 ≠ 0 in K (a nonzero t equals t·1)
    pow_nz      t^d ≠ 0
    s_nz        t^d₁ u^d₂ ≠ 0
  Lean 4 core plus bsd/KEval, bsd/KDom. Proofs by hand.
-/
import bsd.KEval
import bsd.KDom

namespace PowNz
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval KDom

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

include hg hg1 in
theorem kone_nz (t : QP) (ht : KElt g t) (htn : t ≠ []) : kone g ≠ [] := fun h => htn (by
  have e := kmul_one g n hg hg1 t ht
  rw [h, kmul_comm g n hg hg1 t []] at e
  have e2 : kmul g [] t = [] := pmod_nil g n hg hg1
  rw [e2] at e
  exact e.symm)

include hg hg1 in
/-- **Powers of a nonzero element are nonzero.** -/
theorem pow_nz (hnf : NF g) (t : QP) (ht : KElt g t) (htn : t ≠ []) :
    ∀ d : Nat, powG (kmul g) (kone g) t d ≠ []
  | 0 => kone_nz g n hg hg1 t ht htn
  | d + 1 => fun h => by
    have hv := pow_val g n hg hg1 ⟨t, ht⟩ d
    have hm : (kRing g n hg hg1).mul (powG (kRing g n hg hg1).mul (kRing g n hg hg1).one ⟨t, ht⟩ d) ⟨t, ht⟩
        = (kRing g n hg hg1).zero := by
      apply Subtype.ext
      show kmul g (powG (kRing g n hg hg1).mul (kRing g n hg hg1).one ⟨t, ht⟩ d).1 t = []
      rw [hv]
      exact h
    cases dom g n hg hg1 hnf _ _ hm with
    | inl e =>
      rw [hv] at e
      exact pow_nz hnf t ht htn d e
    | inr e => exact htn e

include hg hg1 in
/-- **The scale factor t^d₁ u^d₂ is nonzero.** -/
theorem s_nz (hnf : NF g) (t u : QP) (ht : KElt g t) (hu : KElt g u) (htn : t ≠ []) (hun : u ≠ []) (d1 d2 : Nat) :
    kmul g (powG (kmul g) (kone g) t d1) (powG (kmul g) (kone g) u d2) ≠ [] := fun h => by
  have hv1 := pow_val g n hg hg1 ⟨t, ht⟩ d1
  have hv2 := pow_val g n hg hg1 ⟨u, hu⟩ d2
  have hm : (kRing g n hg hg1).mul (powG (kRing g n hg hg1).mul (kRing g n hg hg1).one ⟨t, ht⟩ d1)
      (powG (kRing g n hg hg1).mul (kRing g n hg hg1).one ⟨u, hu⟩ d2) = (kRing g n hg hg1).zero := by
    apply Subtype.ext
    show kmul g (powG (kRing g n hg hg1).mul (kRing g n hg hg1).one ⟨t, ht⟩ d1).1
      (powG (kRing g n hg hg1).mul (kRing g n hg hg1).one ⟨u, hu⟩ d2).1 = []
    rw [hv1, hv2]
    exact h
  cases dom g n hg hg1 hnf _ _ hm with
  | inl e =>
    rw [hv1] at e
    exact pow_nz g n hg hg1 hnf t ht htn d1 e
  | inr e =>
    rw [hv2] at e
    exact pow_nz g n hg hg1 hnf u hu hun d2 e

end

end PowNz

#print axioms PowNz.kone_nz
#print axioms PowNz.pow_nz
#print axioms PowNz.s_nz
