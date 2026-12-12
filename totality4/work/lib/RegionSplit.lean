/-
  lib/RegionSplit.lean — T46 shared library (G1953): moving a region hypothesis g(x) ≥ 0 to a split cell. With G_h
  homogeneous of degree d in the masked variables and g = G_h ∘ ds, the cell coordinates ys with
  evs ys es = scMask q mask (evs xs ds) satisfy G_h(es(ys)) = q^d·g(xs) ≥ 0. Used by work/gen_cert.py region_split
  (bisection trees whose leaves are region certificates, lib/RegionBox).

    gen_change     g(xs) ≥ 0, q ≥ 0 ⇒ 0 ≤ G_h(es(ys))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CellSplit
import lib.RegionBox

namespace LibRegionSplit
open DetChain LibRing YMChain LibPolyN LibPolyNFast LibMaskHomog LibPsatzN

section
variable {R : Type} (K : CRing R) (O : ORing K)

/-- **A region hypothesis in cell coordinates.** -/
theorem gen_change (g Gh : PEN) (mask : List Bool) (d : Nat) (hh : homogMaskF mask d Gh = true) (ds es : List PEN)
    (hdeh : identF g (substN ds Gh) = true) (q : R) (hq : O.le K.zero q) (xs ys : List R)
    (hrel : evs K ys es = scMask K q mask (evs K xs ds)) (hg : O.le K.zero (evalEN K xs g)) :
    O.le K.zero (evalEN K ys (substN es Gh)) := by
  rw [eval_substN, hrel, homog_mask_scale K Gh mask d hh q, ← eval_substN, ← identF_sound K _ _ hdeh xs]
  exact O.mul_nonneg _ _ (LibChebPow.pw_nonneg K O _ hq d) hg

end

end LibRegionSplit

#print axioms LibRegionSplit.gen_change
