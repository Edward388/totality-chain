/- hodge/R49/A44.lean — T41 cycle 192: m = 49 reach check, first entry 44 (adaptive split, pieces ≤ 20000 lists, rfl). -/
import hodge.Reach49Defs

namespace Reach49A44
open Reach49

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_44 : arf 49 U49 6 [44] 5 44 = true := rfl

end Reach49A44

#print axioms Reach49A44.q_44
