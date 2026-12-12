/-
  hodge/Pairs4c.lean — T41 cycle 999 (goal G529b, finite path): Pairs4 extended to the prime p = 31: every balanced
  length-4 character of the degree-31 Fermat surface is a union of two complementary pairs (rfl, no heartbeat limit).
  With Pairs4 / Pairs4b: length 4 settled for all odd primes p ≤ 31.

  Lean 4 core plus hodge/Pairs4 (badQ), rfl.
-/
import hodge.Pairs4

namespace Pairs4c
open Pairs4

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem r31 : badQ 31 = [] := rfl

end Pairs4c

#print axioms Pairs4c.r31
