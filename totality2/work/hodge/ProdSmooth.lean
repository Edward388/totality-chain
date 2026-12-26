/-
  hodge/ProdSmooth.lean — HODGE goal HC-T1d-2c-6e3e (each simplex of the Segre product map is C^1): for a product
  chain c of length at most 5 (a simplex of the product complex of P^1 x P^1, dimension c.length - 1), the simplex
      prodSS c = (c.length - 1, prodSig c, prodDer c)
  with values in C^4 (the Segre coordinates z_i w_j of hodge/ProdMap) and the product-rule derivatives is smooth in the
  sense IsSmooth 3 of stmt/hodgef/Simplex: the map and each derivative are uniformly continuous
  (hodge/ProdUC.prod_uc, hodge/ProdDer.der_uc) and the C^1 remainder clause holds (hodge/ProdC1.prod_c1).
    prodSS       the simplex
    prod_smooth  the statement
  Lean 4 core plus hodge/ProdUC, hodge/ProdC1. Proofs by hand.
-/
import hodge.ProdUC
import hodge.ProdC1

namespace ProdSmooth
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap ProdMap

/-- **The product simplex with its map to C^4 and its derivatives.** -/
def prodSS (c : Simp) : SSimplex := ⟨c.length - 1, prodSig c, ProdDer.prodDer c⟩

/-- **Every simplex of the Segre product map is C^1.** -/
theorem prod_smooth (c : Simp) (hc : c.length ≤ 5) : IsSmooth 3 (prodSS c) :=
  ⟨ProdUC.prod_uc c hc, fun b hb => ProdDer.der_uc c hc b hb, ProdC1.prod_c1 c hc⟩

end ProdSmooth

#print axioms ProdSmooth.prodSS
#print axioms ProdSmooth.prod_smooth
