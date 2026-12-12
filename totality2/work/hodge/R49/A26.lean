/- hodge/R49/A26.lean — T41 cycle 192: m = 49 reach check, first entry 26 (adaptive split, pieces ≤ 20000 lists, rfl). -/
import hodge.Reach49Defs

namespace Reach49A26
open Reach49

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_26_26 : arf 49 U49 6 [26, 26] 4 26 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_26_27 : arf 49 U49 6 [26, 27] 4 27 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_26_28 : arf 49 U49 6 [26, 28] 4 28 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_26_29 : arf 49 U49 6 [26, 29] 4 29 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_26_30 : arf 49 U49 6 [26, 30] 4 30 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_26_31 : arf 49 U49 6 [26, 31] 4 31 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_26_32 : arf 49 U49 6 [26, 32] 4 32 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_26_33 : arf 49 U49 6 [26, 33] 4 33 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_26_34 : arf 49 U49 6 [26, 34] 4 34 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_26_35 : arf 49 U49 6 [26, 35] 4 35 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_26_36 : arf 49 U49 6 [26, 36] 4 36 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_26_37 : arf 49 U49 6 [26, 37] 4 37 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_26_38 : arf 49 U49 6 [26, 38] 4 38 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_26_39 : arf 49 U49 6 [26, 39] 4 39 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_26_40 : arf 49 U49 6 [26, 40] 4 40 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_26_41 : arf 49 U49 6 [26, 41] 4 41 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_26_42 : arf 49 U49 6 [26, 42] 4 42 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_26_43 : arf 49 U49 6 [26, 43] 4 43 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_26_44 : arf 49 U49 6 [26, 44] 4 44 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_26_45 : arf 49 U49 6 [26, 45] 4 45 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_26_46 : arf 49 U49 6 [26, 46] 4 46 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_26_47 : arf 49 U49 6 [26, 47] 4 47 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_26_48 : arf 49 U49 6 [26, 48] 4 48 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_26 : arf 49 U49 6 [26] 5 26 = true := by
  rw [arf_split]
  exact all_cons_true _ _ _ q_26_26 (all_cons_true _ _ _ q_26_27 (all_cons_true _ _ _ q_26_28 (all_cons_true _ _ _ q_26_29 (all_cons_true _ _ _ q_26_30 (all_cons_true _ _ _ q_26_31 (all_cons_true _ _ _ q_26_32 (all_cons_true _ _ _ q_26_33 (all_cons_true _ _ _ q_26_34 (all_cons_true _ _ _ q_26_35 (all_cons_true _ _ _ q_26_36 (all_cons_true _ _ _ q_26_37 (all_cons_true _ _ _ q_26_38 (all_cons_true _ _ _ q_26_39 (all_cons_true _ _ _ q_26_40 (all_cons_true _ _ _ q_26_41 (all_cons_true _ _ _ q_26_42 (all_cons_true _ _ _ q_26_43 (all_cons_true _ _ _ q_26_44 (all_cons_true _ _ _ q_26_45 (all_cons_true _ _ _ q_26_46 (all_cons_true _ _ _ q_26_47 (all_cons_true _ _ _ q_26_48 (rfl)))))))))))))))))))))))

end Reach49A26

#print axioms Reach49A26.q_26
