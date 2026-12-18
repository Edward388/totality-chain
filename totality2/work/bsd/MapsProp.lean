/-
  bsd/MapsProp.lean — BSD goal T39F-E1c-4 -9 (moving the image of a cover along proportionality): if a cover sends
  xs to W (MapsTo of stmt/bsdf/Sha) and W is proportional to a nonzero canonical R, then the cover sends xs to R
  (bsd/PropTrans.prop_trans through the nonzero W, bsd/MapsUniq.mem_idx). With bsd/AffRel this gives the MapsTo
  value of AddRelK in the affine branch.
    maps_of_prop   the statement
  Lean 4 core plus bsd/MapsUniq. Proofs by hand.
-/
import bsd.MapsUniq

namespace MapsProp
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing

/-- **The image of a cover moves along proportionality.** -/
theorem maps_of_prop (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ) (hnf : NF g)
    (cover : List (List IPoly)) (xs W R : List QP)
    (hW : ∀ a, a ∈ W → KElt g a) (hR : ∀ a, a ∈ R → KElt g a)
    (hval : ∀ tup, tup ∈ cover → ∀ a, a ∈ valAt g tup xs → KElt g a)
    (hm : MapsTo g cover xs W) (hp : PropK g W R) (hnz : NzK R) : MapsTo g cover xs R := by
  obtain ⟨⟨a, ha, ha0⟩, hex, hall⟩ := hm
  obtain ⟨k, hk⟩ := MapsUniq.mem_idx a ha0 W ha
  exact ⟨hnz, hex, fun tup ht hn =>
    PropTrans.prop_trans g n hg hg1 hnf _ W R (hval tup ht) hW hR k hk (hall tup ht hn) hp⟩

end MapsProp

#print axioms MapsProp.maps_of_prop
