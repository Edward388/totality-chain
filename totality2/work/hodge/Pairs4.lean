/-
  hodge/Pairs4.lean — T41 cycle 821 (goal G532): for the primes p ≤ 19 every balanced length-4 character of the
  degree-p Fermat surface is a union of two complementary pairs (rfl). The general statement for every prime
  (G529b, and its length-6 form) is equivalent to the symmetry of multisets with constant fractional-part sums over
  all units, whose standard proof uses L(1, χ) ≠ 0 for the odd characters χ mod p — recorded in OPEN_LEMMAS_HODGE.

  Lean 4 core plus hodge/Len4Class (quads), hodge/Pairs6Small (allPairs), rfl.
-/
import hodge.Len4Class
import hodge.Pairs6Small

namespace Pairs4
open Indecomp Len4Class Pairs6Small

def badQ (m : Nat) : List (List Nat) := (quads m).filter (fun c => bal m c && !allPairs m 5 c)

set_option maxRecDepth 200000 in
theorem r5 : badQ 5 = [] := rfl
set_option maxRecDepth 200000 in
theorem r7 : badQ 7 = [] := rfl
set_option maxRecDepth 200000 in
theorem r11 : badQ 11 = [] := rfl
set_option maxRecDepth 200000 in
theorem r13 : badQ 13 = [] := rfl
set_option maxRecDepth 200000 in
theorem r17 : badQ 17 = [] := rfl
set_option maxRecDepth 200000 in
theorem r19 : badQ 19 = [] := rfl

end Pairs4

#print axioms Pairs4.r5
#print axioms Pairs4.r7
#print axioms Pairs4.r11
#print axioms Pairs4.r13
#print axioms Pairs4.r17
#print axioms Pairs4.r19
