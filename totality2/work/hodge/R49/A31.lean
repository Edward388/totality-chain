/- hodge/R49/A31.lean — T41 cycle 192: m = 49 reach check, first entry 31 (adaptive split, pieces ≤ 20000 lists, rfl). -/
import hodge.Reach49Defs

namespace Reach49A31
open Reach49

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_31_31 : arf 49 U49 6 [31, 31] 4 31 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_31_32 : arf 49 U49 6 [31, 32] 4 32 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_31_33 : arf 49 U49 6 [31, 33] 4 33 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_31_34 : arf 49 U49 6 [31, 34] 4 34 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_31_35 : arf 49 U49 6 [31, 35] 4 35 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_31_36 : arf 49 U49 6 [31, 36] 4 36 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_31_37 : arf 49 U49 6 [31, 37] 4 37 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_31_38 : arf 49 U49 6 [31, 38] 4 38 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_31_39 : arf 49 U49 6 [31, 39] 4 39 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_31_40 : arf 49 U49 6 [31, 40] 4 40 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_31_41 : arf 49 U49 6 [31, 41] 4 41 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_31_42 : arf 49 U49 6 [31, 42] 4 42 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_31_43 : arf 49 U49 6 [31, 43] 4 43 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_31_44 : arf 49 U49 6 [31, 44] 4 44 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_31_45 : arf 49 U49 6 [31, 45] 4 45 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_31_46 : arf 49 U49 6 [31, 46] 4 46 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_31_47 : arf 49 U49 6 [31, 47] 4 47 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_31_48 : arf 49 U49 6 [31, 48] 4 48 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_31 : arf 49 U49 6 [31] 5 31 = true := by
  rw [arf_split]
  exact all_cons_true _ _ _ q_31_31 (all_cons_true _ _ _ q_31_32 (all_cons_true _ _ _ q_31_33 (all_cons_true _ _ _ q_31_34 (all_cons_true _ _ _ q_31_35 (all_cons_true _ _ _ q_31_36 (all_cons_true _ _ _ q_31_37 (all_cons_true _ _ _ q_31_38 (all_cons_true _ _ _ q_31_39 (all_cons_true _ _ _ q_31_40 (all_cons_true _ _ _ q_31_41 (all_cons_true _ _ _ q_31_42 (all_cons_true _ _ _ q_31_43 (all_cons_true _ _ _ q_31_44 (all_cons_true _ _ _ q_31_45 (all_cons_true _ _ _ q_31_46 (all_cons_true _ _ _ q_31_47 (all_cons_true _ _ _ q_31_48 (rfl))))))))))))))))))

end Reach49A31

#print axioms Reach49A31.q_31
