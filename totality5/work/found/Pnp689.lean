/-
  T330 piece 689. found/Pnp689 -- depth reduction for a forward graph on 2^(l + r) nodes (route
  (a)-2, step (v): the cut of the PPST block graph).

  For a graph on q <= 2^(l + r) nodes whose predecessors are smaller, label node j by the l + r bits
  of j (Pnp687). Then r rounds of Valiant's reduction (Pnp684.short_paths) drop the edges counted by
  cs, the round from L + 1 bits to L bits dropping at most a 1/(L + 1) share of all edges, and every
  path of kept edges has at most 2^l nodes (forward_cut). In PPST the dropped edges are the few
  blocks whose contents the alternating machine guesses, and the short paths are what it checks.
    * forward_cut.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp687
import found.Pnp684

namespace Found.Pnp689

open Found.Pnp676 (p2)
open Found.Pnp683 (Bnd sumL drops)
open Found.Pnp684 (PathK short_paths)
open Found.Pnp687 (allE sumD allE_inc len_allE)

/-- Cut a forward graph on at most 2^(l + r) nodes into short paths by dropping few edges. -/
theorem forward_cut (l r q : Nat) (pr : Nat -> List Nat) (hq : q <= p2 (l + r))
    (hpr : forall j, j < q -> forall i, i ∈ pr j -> i < j) :
    Exists fun keep : List Bool × List Bool -> Bool => Exists fun cs : List Nat =>
      cs.length = r /\ Bnd (sumD pr q) l cs /\ drops keep (allE (l + r) pr q) = sumL cs /\
      forall us, PathK (allE (l + r) pr q) keep us -> us.length <= p2 l :=
  match short_paths l r (allE (l + r) pr q) (allE_inc (l + r) q pr hq hpr) with
  | ⟨keep, cs, h1, h2, h3, h4⟩ => ⟨keep, cs, h1, len_allE (l + r) pr q ▸ h2, h3, h4⟩

end Found.Pnp689

#print axioms Found.Pnp689.forward_cut
