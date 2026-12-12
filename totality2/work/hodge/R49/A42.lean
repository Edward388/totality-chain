/- hodge/R49/A42.lean — T41 cycle 192: m = 49 reach check, first entry 42 (adaptive split, pieces ≤ 20000 lists, rfl). -/
import hodge.Reach49Defs

namespace Reach49A42
open Reach49

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_42 : arf 49 U49 6 [42] 5 42 = true := rfl

end Reach49A42

#print axioms Reach49A42.q_42
