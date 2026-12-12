/-
  hodge/Pairs4f.lean — T41 cycle 1037 (goal G529b, finite path, Kamiak): Pairs4 extended to the prime p = 43:
  every balanced length-4 character of the degree-43 Fermat surface is a union of two complementary pairs (rfl, no
  heartbeat limit). With Pairs4, Pairs4b, Pairs4c, Pairs4d: length 4 settled for all odd primes p ≤ 43.

  Lean 4 core plus hodge/Pairs4 (badQ), rfl.
-/
import hodge.Pairs4

namespace Pairs4f
open Pairs4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem r43 : badQ 43 = [] := rfl

end Pairs4f

#print axioms Pairs4f.r43
