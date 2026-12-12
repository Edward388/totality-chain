/- hodge/R49/A35.lean — T41 cycle 192: m = 49 reach check, first entry 35 (adaptive split, pieces ≤ 20000 lists, rfl). -/
import hodge.Reach49Defs

namespace Reach49A35
open Reach49

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_35 : arf 49 U49 6 [35] 5 35 = true := rfl

end Reach49A35

#print axioms Reach49A35.q_35
