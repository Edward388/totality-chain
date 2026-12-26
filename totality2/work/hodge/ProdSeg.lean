/-
  hodge/ProdSeg.lean — HODGE goal HC-T1d-2c-6e2 (the Segre product map in coordinates): for a product chain c with
  projections s1 = c.map p1 and s2 = c.map p2, the four coordinates of hodge/ProdMap.prodSig are the constant
  sequences of the products of the octahedral coordinates (hodge/OctComp.fv):
      prodSig c t = [z0 w0, z0 w1, z1 w0, z1 w1],   z_i = fv s1 i t,  w_j = fv s2 j t          (prod_eq)
  so the C^1 bounds of hodge/ProdRem (prod_rem) and hodge/RemDist (rem_dist) apply to each coordinate.
    hd0, hd1      the two coordinates of an octahedral map as heads
    prod_eq       the statement
  Lean 4 core plus hodge/ProdMap, hodge/ProdRem. Proofs by hand.
-/
import hodge.ProdMap
import hodge.ProdRem

namespace ProdSeg
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap ProdMap SegreP LipProd OctComp

theorem hd0 (s : Simp) (t : List Q) : hdC (sigMap s t) = cst (fv s 0 t) := by
  unfold sigMap fv
  cases south s <;> rfl

theorem hd1 (s : Simp) (t : List Q) : hdC (tlC (sigMap s t)) = cst (fv s 1 t) := by
  unfold sigMap fv
  cases south s <;> rfl

/-- **The Segre product map is the list of the four coordinate products.** -/
theorem prod_eq (c : Simp) (t : List Q) :
    prodSig c t = [cst (fmul (fv (c.map p1) 0) (fv (c.map p2) 0) t), cst (fmul (fv (c.map p1) 0) (fv (c.map p2) 1) t),
      cst (fmul (fv (c.map p1) 1) (fv (c.map p2) 0) t), cst (fmul (fv (c.map p1) 1) (fv (c.map p2) 1) t)] := by
  unfold prodSig
  rw [hd0, hd1, hd0, hd1]
  rfl

end ProdSeg

#print axioms ProdSeg.hd0
#print axioms ProdSeg.hd1
#print axioms ProdSeg.prod_eq
