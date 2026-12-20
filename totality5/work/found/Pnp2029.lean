/-
  T330 piece 2029. found/Pnp2029 -- the predecessor lists from the claim check up to a node bound
  (route (a)-2, concrete checker H10 step (iv), rebuild on the bounded claim check): claims that pass
  the universal check at the nodes j + 1 with j <= B give the predecessor lists of the skeleton at the
  nodes up to B + 1 (prP_eqB; prP_eq, Pnp1287, asks the check at every node).

  prP_eqB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1287
import found.Pnp1286

namespace Found.Pnp2029

set_option autoImplicit false

open Found.Pnp1286 (LCk)
open Found.Pnp1287 (prP tp)

theorem prP_eqB (sz k : Nat) (H : Nat -> List (Prod Nat Nat)) (C : Nat -> Nat -> Nat -> Prod Bool Nat) (B : Nat)
    (h : forall j r e w', j <= B -> r < k -> e < 2 -> LCk (tp sz H r e (j + 1)) (j + 1) (C (j + 1) r e).1 (C (j + 1) r e).2 w') :
    forall j, j <= B + 1 -> prP k C j = Found.Pnp741.prH sz k H j
  | 0, _ => rfl
  | j + 1, hj => congrArg (List.cons j) (Found.Pnp1287.prC_eq sz H (C (j + 1)) j k (fun r hr e he =>
      (Found.Pnp1286.lck_iff _ (j + 1) _ _).mp (fun w' => h j r e w' (Nat.le_of_succ_le_succ hj) hr he)))

end Found.Pnp2029

#print axioms Found.Pnp2029.prP_eqB
