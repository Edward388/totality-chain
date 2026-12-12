/- hodge/R49/A29.lean — T41 cycle 192: m = 49 reach check, first entry 29 (adaptive split, pieces ≤ 20000 lists, rfl). -/
import hodge.Reach49Defs

namespace Reach49A29
open Reach49

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_29_29 : arf 49 U49 6 [29, 29] 4 29 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_29_30 : arf 49 U49 6 [29, 30] 4 30 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_29_31 : arf 49 U49 6 [29, 31] 4 31 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_29_32 : arf 49 U49 6 [29, 32] 4 32 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_29_33 : arf 49 U49 6 [29, 33] 4 33 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_29_34 : arf 49 U49 6 [29, 34] 4 34 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_29_35 : arf 49 U49 6 [29, 35] 4 35 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_29_36 : arf 49 U49 6 [29, 36] 4 36 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_29_37 : arf 49 U49 6 [29, 37] 4 37 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_29_38 : arf 49 U49 6 [29, 38] 4 38 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_29_39 : arf 49 U49 6 [29, 39] 4 39 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_29_40 : arf 49 U49 6 [29, 40] 4 40 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_29_41 : arf 49 U49 6 [29, 41] 4 41 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_29_42 : arf 49 U49 6 [29, 42] 4 42 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_29_43 : arf 49 U49 6 [29, 43] 4 43 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_29_44 : arf 49 U49 6 [29, 44] 4 44 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_29_45 : arf 49 U49 6 [29, 45] 4 45 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_29_46 : arf 49 U49 6 [29, 46] 4 46 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_29_47 : arf 49 U49 6 [29, 47] 4 47 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_29_48 : arf 49 U49 6 [29, 48] 4 48 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_29 : arf 49 U49 6 [29] 5 29 = true := by
  rw [arf_split]
  exact all_cons_true _ _ _ q_29_29 (all_cons_true _ _ _ q_29_30 (all_cons_true _ _ _ q_29_31 (all_cons_true _ _ _ q_29_32 (all_cons_true _ _ _ q_29_33 (all_cons_true _ _ _ q_29_34 (all_cons_true _ _ _ q_29_35 (all_cons_true _ _ _ q_29_36 (all_cons_true _ _ _ q_29_37 (all_cons_true _ _ _ q_29_38 (all_cons_true _ _ _ q_29_39 (all_cons_true _ _ _ q_29_40 (all_cons_true _ _ _ q_29_41 (all_cons_true _ _ _ q_29_42 (all_cons_true _ _ _ q_29_43 (all_cons_true _ _ _ q_29_44 (all_cons_true _ _ _ q_29_45 (all_cons_true _ _ _ q_29_46 (all_cons_true _ _ _ q_29_47 (all_cons_true _ _ _ q_29_48 (rfl))))))))))))))))))))

end Reach49A29

#print axioms Reach49A29.q_29
