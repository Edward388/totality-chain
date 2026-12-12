/-
  hodge/Pairs6Small.lean — T41 cycle 818 (goal G529): for the primes p = 5, 7, 11, 13 every balanced length-6
  character of the degree-p Fermat fourfold is a union of three complementary pairs (rfl; p = 17, 19 in
  hodge/Pairs6 on Kamiak). Computation: count C((p+3)/2, 3) for every prime p ≤ 47.

  Lean 4 core plus hodge/Len6Decomp (sexts), rfl.
-/
import hodge.Len6Decomp

namespace Pairs6Small
open Indecomp Len6Decomp

def allPairs (m : Nat) : Nat → List Nat → Bool
  | 0, _ => false
  | _, [] => true
  | f + 1, x :: l => l.contains (m - x) && allPairs m f (l.erase (m - x))

def badP (m : Nat) : List (List Nat) := (sexts m).filter (fun c => bal m c && !allPairs m 7 c)

set_option maxRecDepth 200000 in
theorem q5 : badP 5 = [] := rfl
set_option maxRecDepth 200000 in
theorem q7 : badP 7 = [] := rfl
set_option maxRecDepth 200000 in
theorem q11 : badP 11 = [] := rfl
set_option maxRecDepth 200000 in
theorem q13 : badP 13 = [] := rfl

end Pairs6Small

#print axioms Pairs6Small.q5
#print axioms Pairs6Small.q7
#print axioms Pairs6Small.q11
#print axioms Pairs6Small.q13
