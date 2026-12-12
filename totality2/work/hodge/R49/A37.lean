/- hodge/R49/A37.lean — T41 cycle 192: m = 49 reach check, first entry 37 (adaptive split, pieces ≤ 20000 lists, rfl). -/
import hodge.Reach49Defs

namespace Reach49A37
open Reach49

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_37 : arf 49 U49 6 [37] 5 37 = true := rfl

end Reach49A37

#print axioms Reach49A37.q_37
