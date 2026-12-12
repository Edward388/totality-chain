/- hodge/R49/A39.lean — T41 cycle 192: m = 49 reach check, first entry 39 (adaptive split, pieces ≤ 20000 lists, rfl). -/
import hodge.Reach49Defs

namespace Reach49A39
open Reach49

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_39 : arf 49 U49 6 [39] 5 39 = true := rfl

end Reach49A39

#print axioms Reach49A39.q_39
