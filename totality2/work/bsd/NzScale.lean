/-
  bsd/NzScale.lean — BSD goal T39F-E1c-4 (nonzero vectors stay nonzero under scaling): over K = ℚ[t]/(g) with g
  irreducible (NF g), multiplying every entry of a vector with a nonzero entry by a nonzero canonical t gives a
  vector with a nonzero entry (bsd/KDom.dom: K has no zero divisors). Together with bsd/PropScale this carries
  MapsTo (stmt/bsdf/Sha) between representatives of the same projective points.
    mem_map'    a ∈ v ⇒ f a ∈ v.map f
    nzk_scale   NzK v ⇒ NzK (v·t)   (t ≠ 0, entries canonical)
  Lean 4 core plus bsd/KDom. Proofs by hand.
-/
import bsd.KDom

namespace NzScale
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing KDom

theorem mem_map' {α β : Type} (f : α → β) (a : α) : ∀ v : List α, a ∈ v → f a ∈ v.map f
  | [], h => nomatch h
  | x :: v, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail (f x) (mem_map' f a v h')

/-- **Scaling by a nonzero element keeps a nonzero entry.** -/
theorem nzk_scale (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ) (hnf : NF g)
    (t : QP) (ht : KElt g t) (htn : t ≠ []) (v : List QP) (hv : ∀ a, a ∈ v → KElt g a) (h : NzK v) :
    NzK (v.map (fun a => kmul g a t)) := by
  obtain ⟨a, ha, hne⟩ := h
  refine ⟨kmul g a t, mem_map' (fun a => kmul g a t) a v ha, ?_⟩
  intro hz
  have hm : (kRing g n hg hg1).mul ⟨a, hv a ha⟩ ⟨t, ht⟩ = (kRing g n hg hg1).zero := Subtype.ext hz
  cases dom g n hg hg1 hnf ⟨a, hv a ha⟩ ⟨t, ht⟩ hm with
  | inl e => exact hne e
  | inr e => exact htn e

end NzScale

#print axioms NzScale.mem_map'
#print axioms NzScale.nzk_scale
