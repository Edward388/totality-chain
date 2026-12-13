/-
  bsd/MapsUniq.lean — BSD goal T39F-E1c-4 (the image of a cover is unique): if a cover sends xs to w₁ and to w₂
  (MapsTo of stmt/bsdf/Sha) then w₁ ∼ w₂: both are proportional to a nonzero value vector of one tuple, and
  proportionality is transitive through a nonzero vector in K (bsd/PropTrans.prop_trans, bsd/PropScale.prop_symm).
    mem_idx     a nonzero member gives a nonzero entry index
    maps_uniq   the statement (canonical entries assumed)
  Lean 4 core plus bsd/PropTrans, bsd/PropScale. Proofs by hand.
-/
import bsd.PropTrans
import bsd.PropScale

namespace MapsUniq
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing

theorem mem_idx (a : QP) (ha : a ≠ []) : ∀ v : List QP, a ∈ v → ∃ k, nthD v k [] ≠ []
  | [], h => nomatch h
  | b :: v, h => by
    cases h with
    | head => exact ⟨0, ha⟩
    | tail _ h' =>
      obtain ⟨k, hk⟩ := mem_idx a ha v h'
      exact ⟨k + 1, hk⟩

/-- **Two images of one point under a cover are proportional.** -/
theorem maps_uniq (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ) (hnf : NF g)
    (cover : List (List IPoly)) (xs w1 w2 : List QP)
    (hw1 : ∀ a, a ∈ w1 → KElt g a) (hw2 : ∀ a, a ∈ w2 → KElt g a)
    (hval : ∀ tup, tup ∈ cover → ∀ a, a ∈ valAt g tup xs → KElt g a)
    (h1 : MapsTo g cover xs w1) (h2 : MapsTo g cover xs w2) : PropK g w1 w2 := by
  obtain ⟨tup, ht, hnz⟩ := h1.2.1
  obtain ⟨a, ham, ha⟩ := hnz
  obtain ⟨k, hk⟩ := mem_idx a ha (valAt g tup xs) ham
  have p1 := h1.2.2 tup ht ⟨a, ham, ha⟩
  have p2 := h2.2.2 tup ht ⟨a, ham, ha⟩
  exact PropTrans.prop_trans g n hg hg1 hnf w1 (valAt g tup xs) w2 hw1 (hval tup ht) hw2 k hk
    (PropScale.prop_symm g n hg hg1 _ _ p1) p2

end MapsUniq

#print axioms MapsUniq.mem_idx
#print axioms MapsUniq.maps_uniq
