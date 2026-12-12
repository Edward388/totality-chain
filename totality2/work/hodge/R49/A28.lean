/- hodge/R49/A28.lean — T41 cycle 192: m = 49 reach check, first entry 28 (adaptive split, pieces ≤ 20000 lists, rfl). -/
import hodge.Reach49Defs

namespace Reach49A28
open Reach49

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_28_28 : arf 49 U49 6 [28, 28] 4 28 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_28_29 : arf 49 U49 6 [28, 29] 4 29 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_28_30 : arf 49 U49 6 [28, 30] 4 30 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_28_31 : arf 49 U49 6 [28, 31] 4 31 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_28_32 : arf 49 U49 6 [28, 32] 4 32 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_28_33 : arf 49 U49 6 [28, 33] 4 33 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_28_34 : arf 49 U49 6 [28, 34] 4 34 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_28_35 : arf 49 U49 6 [28, 35] 4 35 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_28_36 : arf 49 U49 6 [28, 36] 4 36 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_28_37 : arf 49 U49 6 [28, 37] 4 37 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_28_38 : arf 49 U49 6 [28, 38] 4 38 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_28_39 : arf 49 U49 6 [28, 39] 4 39 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_28_40 : arf 49 U49 6 [28, 40] 4 40 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_28_41 : arf 49 U49 6 [28, 41] 4 41 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_28_42 : arf 49 U49 6 [28, 42] 4 42 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_28_43 : arf 49 U49 6 [28, 43] 4 43 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_28_44 : arf 49 U49 6 [28, 44] 4 44 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_28_45 : arf 49 U49 6 [28, 45] 4 45 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_28_46 : arf 49 U49 6 [28, 46] 4 46 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_28_47 : arf 49 U49 6 [28, 47] 4 47 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_28_48 : arf 49 U49 6 [28, 48] 4 48 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_28 : arf 49 U49 6 [28] 5 28 = true := by
  rw [arf_split]
  exact all_cons_true _ _ _ q_28_28 (all_cons_true _ _ _ q_28_29 (all_cons_true _ _ _ q_28_30 (all_cons_true _ _ _ q_28_31 (all_cons_true _ _ _ q_28_32 (all_cons_true _ _ _ q_28_33 (all_cons_true _ _ _ q_28_34 (all_cons_true _ _ _ q_28_35 (all_cons_true _ _ _ q_28_36 (all_cons_true _ _ _ q_28_37 (all_cons_true _ _ _ q_28_38 (all_cons_true _ _ _ q_28_39 (all_cons_true _ _ _ q_28_40 (all_cons_true _ _ _ q_28_41 (all_cons_true _ _ _ q_28_42 (all_cons_true _ _ _ q_28_43 (all_cons_true _ _ _ q_28_44 (all_cons_true _ _ _ q_28_45 (all_cons_true _ _ _ q_28_46 (all_cons_true _ _ _ q_28_47 (all_cons_true _ _ _ q_28_48 (rfl)))))))))))))))))))))

end Reach49A28

#print axioms Reach49A28.q_28
