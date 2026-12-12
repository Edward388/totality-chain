/-
  hodge/Pairs4g.lean — T41 cycle 1073 (goal G529b, finite path, Kamiak): Pairs4 extended to the prime p = 47:
  every balanced length-4 character of the degree-47 Fermat surface is a union of two complementary pairs (rfl, no
  heartbeat limit). With Pairs4, Pairs4b, Pairs4c, Pairs4d: length 4 settled for all odd primes p ≤ 47.

  Lean 4 core plus hodge/Pairs4 (badQ), rfl.
-/
import hodge.Pairs4

namespace Pairs4g
open Pairs4

set_option maxHeartbeats 0 in
set_option maxRecDepth 4000000 in
theorem r47 : badQ 47 = [] := rfl

end Pairs4g

#print axioms Pairs4g.r47
