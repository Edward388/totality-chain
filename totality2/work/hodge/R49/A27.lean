/- hodge/R49/A27.lean — T41 cycle 192: m = 49 reach check, first entry 27 (adaptive split, pieces ≤ 20000 lists, rfl). -/
import hodge.Reach49Defs

namespace Reach49A27
open Reach49

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_27_27 : arf 49 U49 6 [27, 27] 4 27 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_27_28 : arf 49 U49 6 [27, 28] 4 28 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_27_29 : arf 49 U49 6 [27, 29] 4 29 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_27_30 : arf 49 U49 6 [27, 30] 4 30 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_27_31 : arf 49 U49 6 [27, 31] 4 31 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_27_32 : arf 49 U49 6 [27, 32] 4 32 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_27_33 : arf 49 U49 6 [27, 33] 4 33 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_27_34 : arf 49 U49 6 [27, 34] 4 34 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_27_35 : arf 49 U49 6 [27, 35] 4 35 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_27_36 : arf 49 U49 6 [27, 36] 4 36 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_27_37 : arf 49 U49 6 [27, 37] 4 37 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_27_38 : arf 49 U49 6 [27, 38] 4 38 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_27_39 : arf 49 U49 6 [27, 39] 4 39 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_27_40 : arf 49 U49 6 [27, 40] 4 40 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_27_41 : arf 49 U49 6 [27, 41] 4 41 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_27_42 : arf 49 U49 6 [27, 42] 4 42 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_27_43 : arf 49 U49 6 [27, 43] 4 43 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_27_44 : arf 49 U49 6 [27, 44] 4 44 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_27_45 : arf 49 U49 6 [27, 45] 4 45 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_27_46 : arf 49 U49 6 [27, 46] 4 46 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_27_47 : arf 49 U49 6 [27, 47] 4 47 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_27_48 : arf 49 U49 6 [27, 48] 4 48 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_27 : arf 49 U49 6 [27] 5 27 = true := by
  rw [arf_split]
  exact all_cons_true _ _ _ q_27_27 (all_cons_true _ _ _ q_27_28 (all_cons_true _ _ _ q_27_29 (all_cons_true _ _ _ q_27_30 (all_cons_true _ _ _ q_27_31 (all_cons_true _ _ _ q_27_32 (all_cons_true _ _ _ q_27_33 (all_cons_true _ _ _ q_27_34 (all_cons_true _ _ _ q_27_35 (all_cons_true _ _ _ q_27_36 (all_cons_true _ _ _ q_27_37 (all_cons_true _ _ _ q_27_38 (all_cons_true _ _ _ q_27_39 (all_cons_true _ _ _ q_27_40 (all_cons_true _ _ _ q_27_41 (all_cons_true _ _ _ q_27_42 (all_cons_true _ _ _ q_27_43 (all_cons_true _ _ _ q_27_44 (all_cons_true _ _ _ q_27_45 (all_cons_true _ _ _ q_27_46 (all_cons_true _ _ _ q_27_47 (all_cons_true _ _ _ q_27_48 (rfl))))))))))))))))))))))

end Reach49A27

#print axioms Reach49A27.q_27
