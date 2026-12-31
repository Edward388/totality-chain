/-
  hodge/MargClose.lean — HODGE goal HC-T1d-2c-8c2c-6c (close marginals give close points): for two points P, P' of
  staircase simplices of the product complex (possibly different simplices), if their cumulative marginals
  (hodge/StairMarg.cum1, cum2) differ by at most e at every index up to 6, then every coordinate differs by at most
  4e (written 0 + ((e + e) + (e + e)), the form of hodge/OvlLip.ovl_lip):
      |P (enc i r) - P' (enc i r)| <= 4e   for i, r < 6                                      (marg_close)
  This is the "factor data determine the product point" half of the injective clause of the P1 x P1 triangulation.
  Lean 4 core plus hodge/StairMarg. Proofs by hand.
-/
import hodge.StairMarg

namespace MargClose
open Open.HodgeF LibRat Open.RQ QBle LibRing OctInj OvlLip CumLip OvlCum ChainCum ChainCoord StairMarg

local notation "A" => ratR.add
local notation "N" => ratR.neg

/-- **Close cumulative marginals give close coordinates.** -/
theorem marg_close (s1 s2 : Simp) (h1 : s1 ∈ P1Oct.octK) (h2 : s2 ∈ P1Oct.octK) (pat : List Bool)
    (hp : pat ∈ StairC.pats (StairC.lenP s1) (StairC.lenP s2)) (t : List Q) (hu : NNW (bary t))
    (hl : (StairC.stairL s1 true pat 0).length ≤ (bary t).length)
    (s1' s2' : Simp) (h1' : s1' ∈ P1Oct.octK) (h2' : s2' ∈ P1Oct.octK) (pat' : List Bool)
    (hp' : pat' ∈ StairC.pats (StairC.lenP s1') (StairC.lenP s2')) (t' : List Q) (hu' : NNW (bary t'))
    (hl' : (StairC.stairL s1' true pat' 0).length ≤ (bary t').length) (e : Q) (ne : ratPos.nn e)
    (hc1 : ∀ i, i ≤ 6 → LB (A (cum1 (kPoint 36 (StairC.stairC s1 s2 pat 0 0) t) i)
      (N (cum1 (kPoint 36 (StairC.stairC s1' s2' pat' 0 0) t') i))) e)
    (hc2 : ∀ r, r ≤ 6 → LB (A (cum2 (kPoint 36 (StairC.stairC s1 s2 pat 0 0) t) r)
      (N (cum2 (kPoint 36 (StairC.stairC s1' s2' pat' 0 0) t') r))) e)
    (i r : Nat) (hi : i < 6) (hr : r < 6) :
    LB (A (nthD (kPoint 36 (StairC.stairC s1 s2 pat 0 0) t) (ProdOct.enc i r) zeroQ)
      (N (nthD (kPoint 36 (StairC.stairC s1' s2' pat' 0 0) t') (ProdOct.enc i r) zeroQ))) (A ratR.zero (A (A e e) (A e e))) := by
  rw [stair_marg s1 s2 h1 h2 pat hp t hu hl i r hi hr, stair_marg s1' s2' h1' h2' pat' hp' t' hu' hl' i r hi hr]
  exact ovl_lip _ _ _ _ _ _ _ _ e e e e ne ne ne ne (hc1 i (Nat.le_of_lt hi)) (hc1 (i + 1) hi)
    (hc2 r (Nat.le_of_lt hr)) (hc2 (r + 1) hr)

end MargClose

#print axioms MargClose.marg_close
