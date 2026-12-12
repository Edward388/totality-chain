/- hodge/R49/A46.lean — T41 cycle 192: m = 49 reach check, first entry 46 (adaptive split, pieces ≤ 20000 lists, rfl). -/
import hodge.Reach49Defs

namespace Reach49A46
open Reach49

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_46 : arf 49 U49 6 [46] 5 46 = true := rfl

end Reach49A46

#print axioms Reach49A46.q_46
