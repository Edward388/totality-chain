/-
  hodge/Pairs4b.lean — T41 cycle 843 (goal G553): Pairs4 extended to the primes p = 23, 29: every balanced
  length-4 character of the degree-p Fermat surface is a union of two complementary pairs (rfl, no heartbeat limit).

  Lean 4 core plus hodge/Pairs4 (badQ), rfl.
-/
import hodge.Pairs4

namespace Pairs4b
open Pairs4

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem r23 : badQ 23 = [] := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem r29 : badQ 29 = [] := rfl

end Pairs4b

#print axioms Pairs4b.r23
#print axioms Pairs4b.r29
