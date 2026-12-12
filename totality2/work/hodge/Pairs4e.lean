/-
  hodge/Pairs4e.lean — T41 cycle 1008 (goal G529b, finite path, Kamiak): Pairs4 extended to the prime p = 41:
  every balanced length-4 character of the degree-p Fermat surface is a union of two complementary pairs (rfl, no
  heartbeat limit). With Pairs4, Pairs4b, Pairs4c, Pairs4d: length 4 settled for all odd primes p ≤ 41 (p = 43 in Pairs4f).

  Lean 4 core plus hodge/Pairs4 (badQ), rfl.
-/
import hodge.Pairs4

namespace Pairs4e
open Pairs4

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem r41 : badQ 41 = [] := rfl

end Pairs4e

#print axioms Pairs4e.r41
