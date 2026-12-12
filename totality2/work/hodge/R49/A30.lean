/- hodge/R49/A30.lean — T41 cycle 192: m = 49 reach check, first entry 30 (adaptive split, pieces ≤ 20000 lists, rfl). -/
import hodge.Reach49Defs

namespace Reach49A30
open Reach49

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_30_30 : arf 49 U49 6 [30, 30] 4 30 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_30_31 : arf 49 U49 6 [30, 31] 4 31 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_30_32 : arf 49 U49 6 [30, 32] 4 32 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_30_33 : arf 49 U49 6 [30, 33] 4 33 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_30_34 : arf 49 U49 6 [30, 34] 4 34 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_30_35 : arf 49 U49 6 [30, 35] 4 35 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_30_36 : arf 49 U49 6 [30, 36] 4 36 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_30_37 : arf 49 U49 6 [30, 37] 4 37 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_30_38 : arf 49 U49 6 [30, 38] 4 38 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_30_39 : arf 49 U49 6 [30, 39] 4 39 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_30_40 : arf 49 U49 6 [30, 40] 4 40 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_30_41 : arf 49 U49 6 [30, 41] 4 41 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_30_42 : arf 49 U49 6 [30, 42] 4 42 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_30_43 : arf 49 U49 6 [30, 43] 4 43 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_30_44 : arf 49 U49 6 [30, 44] 4 44 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_30_45 : arf 49 U49 6 [30, 45] 4 45 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_30_46 : arf 49 U49 6 [30, 46] 4 46 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_30_47 : arf 49 U49 6 [30, 47] 4 47 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_30_48 : arf 49 U49 6 [30, 48] 4 48 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_30 : arf 49 U49 6 [30] 5 30 = true := by
  rw [arf_split]
  exact all_cons_true _ _ _ q_30_30 (all_cons_true _ _ _ q_30_31 (all_cons_true _ _ _ q_30_32 (all_cons_true _ _ _ q_30_33 (all_cons_true _ _ _ q_30_34 (all_cons_true _ _ _ q_30_35 (all_cons_true _ _ _ q_30_36 (all_cons_true _ _ _ q_30_37 (all_cons_true _ _ _ q_30_38 (all_cons_true _ _ _ q_30_39 (all_cons_true _ _ _ q_30_40 (all_cons_true _ _ _ q_30_41 (all_cons_true _ _ _ q_30_42 (all_cons_true _ _ _ q_30_43 (all_cons_true _ _ _ q_30_44 (all_cons_true _ _ _ q_30_45 (all_cons_true _ _ _ q_30_46 (all_cons_true _ _ _ q_30_47 (all_cons_true _ _ _ q_30_48 (rfl)))))))))))))))))))

end Reach49A30

#print axioms Reach49A30.q_30
