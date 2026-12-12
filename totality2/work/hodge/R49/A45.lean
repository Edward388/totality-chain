/- hodge/R49/A45.lean — T41 cycle 192: m = 49 reach check, first entry 45 (adaptive split, pieces ≤ 20000 lists, rfl). -/
import hodge.Reach49Defs

namespace Reach49A45
open Reach49

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_45 : arf 49 U49 6 [45] 5 45 = true := rfl

end Reach49A45

#print axioms Reach49A45.q_45
