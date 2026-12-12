/- hodge/R49/A40.lean — T41 cycle 192: m = 49 reach check, first entry 40 (adaptive split, pieces ≤ 20000 lists, rfl). -/
import hodge.Reach49Defs

namespace Reach49A40
open Reach49

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_40 : arf 49 U49 6 [40] 5 40 = true := rfl

end Reach49A40

#print axioms Reach49A40.q_40
