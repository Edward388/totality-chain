/- hodge/R49/A36.lean — T41 cycle 192: m = 49 reach check, first entry 36 (adaptive split, pieces ≤ 20000 lists, rfl). -/
import hodge.Reach49Defs

namespace Reach49A36
open Reach49

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_36 : arf 49 U49 6 [36] 5 36 = true := rfl

end Reach49A36

#print axioms Reach49A36.q_36
