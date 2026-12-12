/- hodge/R49/A47.lean — T41 cycle 192: m = 49 reach check, first entry 47 (adaptive split, pieces ≤ 20000 lists, rfl). -/
import hodge.Reach49Defs

namespace Reach49A47
open Reach49

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_47 : arf 49 U49 6 [47] 5 47 = true := rfl

end Reach49A47

#print axioms Reach49A47.q_47
