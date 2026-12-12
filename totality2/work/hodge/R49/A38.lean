/- hodge/R49/A38.lean — T41 cycle 192: m = 49 reach check, first entry 38 (adaptive split, pieces ≤ 20000 lists, rfl). -/
import hodge.Reach49Defs

namespace Reach49A38
open Reach49

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_38 : arf 49 U49 6 [38] 5 38 = true := rfl

end Reach49A38

#print axioms Reach49A38.q_38
