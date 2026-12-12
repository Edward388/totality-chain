/-
  hodge/Pairs6.lean — T41 goal G529 (Kamiak): for the primes p = 17, 19 every balanced length-6 character of the
  Fermat fourfold of degree p is a union of three complementary pairs {x, p − x} (so its count is C((p+3)/2, 3) —
  computation: the same count holds for every prime p ≤ 47). By rfl.

  Lean 4 core plus hodge/Len6Decomp (sexts), hodge/Indecomp (bal), rfl.
-/
import hodge.Len6Decomp

namespace Pairs6
open Indecomp Len6Decomp

def allPairs (m : Nat) : Nat → List Nat → Bool
  | 0, _ => false
  | _, [] => true
  | f + 1, x :: l => l.contains (m - x) && allPairs m f (l.erase (m - x))

def badP (m : Nat) : List (List Nat) := (sexts m).filter (fun c => bal m c && !allPairs m 7 c)

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem p17 : badP 17 = [] := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem p19 : badP 19 = [] := rfl

end Pairs6

#print axioms Pairs6.p17
#print axioms Pairs6.p19
