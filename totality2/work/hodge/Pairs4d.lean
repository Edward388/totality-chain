/-
  hodge/Pairs4d.lean — T41 cycle 1001 (goal G529b, finite path, Kamiak): Pairs4 extended to the prime p = 37: every balanced
  length-4 character of the degree-37 Fermat surface is a union of two complementary pairs (rfl, no heartbeat limit).
  With Pairs4, Pairs4b, Pairs4c: length 4 settled for all odd primes p ≤ 37.

  Lean 4 core plus hodge/Pairs4 (badQ), rfl.
-/
import hodge.Pairs4

namespace Pairs4d
open Pairs4

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem r37 : badQ 37 = [] := rfl

end Pairs4d

#print axioms Pairs4d.r37
