/- hodge/R49/A48.lean — T41 cycle 192: m = 49 reach check, first entry 48 (adaptive split, pieces ≤ 20000 lists, rfl). -/
import hodge.Reach49Defs

namespace Reach49A48
open Reach49

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_48 : arf 49 U49 6 [48] 5 48 = true := rfl

end Reach49A48

#print axioms Reach49A48.q_48
