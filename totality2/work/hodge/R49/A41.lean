/- hodge/R49/A41.lean — T41 cycle 192: m = 49 reach check, first entry 41 (adaptive split, pieces ≤ 20000 lists, rfl). -/
import hodge.Reach49Defs

namespace Reach49A41
open Reach49

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_41 : arf 49 U49 6 [41] 5 41 = true := rfl

end Reach49A41

#print axioms Reach49A41.q_41
