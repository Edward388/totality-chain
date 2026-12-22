/-
  T330 piece 2506. found/Pnp2506 -- W37 tool (b), step 8: AND is no function of few MOD_6 gates, read over F_3.
  Walls avoided: W51 (no product over a middle fan-in; the top is any Boolean function), B6/W38 (exact over F_3).
  The F_3 Shannon expansion of Pnp2503 writes F (G x) as a sum of at most prd3 G characters; if it is AND_n, the
  table equals andT n and Pnp2466.and_rank gives 2^n <= prd3 G = prod_g (5 + 6 (1 + 2|L_g|)^2) (junta3). This is
  the F_3 companion of Pnp2501.junta6 (F_4, 3^n <= 2^n prod_g (11 + 18|L_g|)); both are the base case of a depth-3
  count in which a middle gate is a function of its own bottom gates.
    * junta3.
  CIC dependence: none.
-/
import found.Pnp2503
namespace Found.Pnp2506
set_option autoImplicit false
open Found.Pnp2466
open Found.Pnp2468 (tab tab_congr emb_and tab_and andB)
open Found.Pnp2503 (gvsF shF prd3 VGs sum_shF len_shF)
open Found.Pnp2497 (BGF)

/-- **AND_n as any function F of MOD_6 gates G (read from x : Nat -> Bool) forces 2^n <= prod_g (5 + 6(1 + 2|L_g|)^2).** -/
theorem junta3 (n : Nat) (G : List BGF) (F : List Bool -> Bool) (hv : VGs n G)
    (h : forall x : Nat -> Bool, F (gvsF G x) = andB n x) : 2 ^ n <= prd3 G := by
  have e1 : tab n (Found.Pnp2469.sumF n (shF G F)) = andT n := by
    rw [tab_congr n _ _ (fun x => by rw [sum_shF n x G F hv, h x, emb_and]), tab_and]
  rw [Found.Pnp2469.tab_sumF] at e1
  exact Nat.le_trans (and_rank n _ e1) (len_shF G F)

end Found.Pnp2506

#print axioms Found.Pnp2506.junta3
