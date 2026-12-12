/- hodge/R49/A34.lean — T41 cycle 192: m = 49 reach check, first entry 34 (adaptive split, pieces ≤ 20000 lists, rfl). -/
import hodge.Reach49Defs

namespace Reach49A34
open Reach49

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_34 : arf 49 U49 6 [34] 5 34 = true := rfl

end Reach49A34

#print axioms Reach49A34.q_34
