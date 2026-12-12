/-
  T330 piece 349. found/Pnp349 -- the decoder finds the block's term again (route W, algorithmic
  side: twelfth piece toward satisfiability of bounded-depth circuits; the first step of Razborov's
  decoding).

  firstNF D rho is the position of the first term of D that rho does not falsify. If every term of
  D1 is falsified by rho, r extends rho, and r does not falsify t, then the first term of
  D1 ++ t :: D2 not falsified by r is at position |D1| (firstNF_find). The terms of D1 are those
  skipped by the canonical tree before the block of t, and r is rho extended by the code.
    * firstNF;
    * firstNF_find.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp348

namespace Found.Pnp349

open Found.Pnp335 (Ext)
open Found.Pnp337 (Term DNF)
open Found.Pnp339 (falsT)
open Found.Pnp348 (falsT_ext)

/-- Position of the first term not falsified by rho. -/
def firstNF (rho : Nat -> Option Bool) : DNF -> Option Nat
  | [] => none
  | t :: D => match falsT rho t with
    | true => (firstNF rho D).map Nat.succ
    | false => some 0

theorem firstNF_find (rho r : Nat -> Option Bool) (he : Ext rho r) (t : Term) (D2 : DNF)
    (ht : falsT r t = false) :
    forall D1 : DNF, (forall u, u ∈ D1 -> falsT rho u = true) ->
      firstNF r (D1 ++ t :: D2) = some D1.length
  | [], _ => by
    show (match falsT r t with
      | true => (firstNF r D2).map Nat.succ
      | false => some 0) = some 0
    rw [ht]
  | u :: D1, hu => by
    show (match falsT r u with
      | true => (firstNF r (D1 ++ t :: D2)).map Nat.succ
      | false => some 0) = some (D1.length + 1)
    rw [falsT_ext rho r he u (hu u (List.Mem.head D1)),
      firstNF_find rho r he t D2 ht D1 (fun w hw => hu w (List.Mem.tail u hw))]
    rfl

end Found.Pnp349

#print axioms Found.Pnp349.firstNF
#print axioms Found.Pnp349.firstNF_find
