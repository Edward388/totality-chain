/- hodge/R49/A33.lean — T41 cycle 192: m = 49 reach check, first entry 33 (adaptive split, pieces ≤ 20000 lists, rfl). -/
import hodge.Reach49Defs

namespace Reach49A33
open Reach49

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_33 : arf 49 U49 6 [33] 5 33 = true := rfl

end Reach49A33

#print axioms Reach49A33.q_33
