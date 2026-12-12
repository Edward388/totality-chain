/- hodge/R49/A43.lean — T41 cycle 192: m = 49 reach check, first entry 43 (adaptive split, pieces ≤ 20000 lists, rfl). -/
import hodge.Reach49Defs

namespace Reach49A43
open Reach49

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_43 : arf 49 U49 6 [43] 5 43 = true := rfl

end Reach49A43

#print axioms Reach49A43.q_43
