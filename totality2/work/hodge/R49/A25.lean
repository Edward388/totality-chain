/- hodge/R49/A25.lean — T41 cycle 192: m = 49 reach check, first entry 25 (adaptive split, pieces ≤ 20000 lists, rfl). -/
import hodge.Reach49Defs

namespace Reach49A25
open Reach49

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_25_25 : arf 49 U49 6 [25, 25] 4 25 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_25_26 : arf 49 U49 6 [25, 26] 4 26 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_25_27 : arf 49 U49 6 [25, 27] 4 27 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_25_28 : arf 49 U49 6 [25, 28] 4 28 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_25_29 : arf 49 U49 6 [25, 29] 4 29 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_25_30 : arf 49 U49 6 [25, 30] 4 30 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_25_31 : arf 49 U49 6 [25, 31] 4 31 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_25_32 : arf 49 U49 6 [25, 32] 4 32 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_25_33 : arf 49 U49 6 [25, 33] 4 33 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_25_34 : arf 49 U49 6 [25, 34] 4 34 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_25_35 : arf 49 U49 6 [25, 35] 4 35 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_25_36 : arf 49 U49 6 [25, 36] 4 36 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_25_37 : arf 49 U49 6 [25, 37] 4 37 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_25_38 : arf 49 U49 6 [25, 38] 4 38 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_25_39 : arf 49 U49 6 [25, 39] 4 39 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_25_40 : arf 49 U49 6 [25, 40] 4 40 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_25_41 : arf 49 U49 6 [25, 41] 4 41 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_25_42 : arf 49 U49 6 [25, 42] 4 42 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_25_43 : arf 49 U49 6 [25, 43] 4 43 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_25_44 : arf 49 U49 6 [25, 44] 4 44 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_25_45 : arf 49 U49 6 [25, 45] 4 45 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_25_46 : arf 49 U49 6 [25, 46] 4 46 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_25_47 : arf 49 U49 6 [25, 47] 4 47 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_25_48 : arf 49 U49 6 [25, 48] 4 48 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_25 : arf 49 U49 6 [25] 5 25 = true := by
  rw [arf_split]
  exact all_cons_true _ _ _ q_25_25 (all_cons_true _ _ _ q_25_26 (all_cons_true _ _ _ q_25_27 (all_cons_true _ _ _ q_25_28 (all_cons_true _ _ _ q_25_29 (all_cons_true _ _ _ q_25_30 (all_cons_true _ _ _ q_25_31 (all_cons_true _ _ _ q_25_32 (all_cons_true _ _ _ q_25_33 (all_cons_true _ _ _ q_25_34 (all_cons_true _ _ _ q_25_35 (all_cons_true _ _ _ q_25_36 (all_cons_true _ _ _ q_25_37 (all_cons_true _ _ _ q_25_38 (all_cons_true _ _ _ q_25_39 (all_cons_true _ _ _ q_25_40 (all_cons_true _ _ _ q_25_41 (all_cons_true _ _ _ q_25_42 (all_cons_true _ _ _ q_25_43 (all_cons_true _ _ _ q_25_44 (all_cons_true _ _ _ q_25_45 (all_cons_true _ _ _ q_25_46 (all_cons_true _ _ _ q_25_47 (all_cons_true _ _ _ q_25_48 (rfl))))))))))))))))))))))))

end Reach49A25

#print axioms Reach49A25.q_25
