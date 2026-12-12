/- hodge/R49/A32.lean — T41 cycle 192: m = 49 reach check, first entry 32 (adaptive split, pieces ≤ 20000 lists, rfl). -/
import hodge.Reach49Defs

namespace Reach49A32
open Reach49

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_32_32 : arf 49 U49 6 [32, 32] 4 32 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_32_33 : arf 49 U49 6 [32, 33] 4 33 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_32_34 : arf 49 U49 6 [32, 34] 4 34 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_32_35 : arf 49 U49 6 [32, 35] 4 35 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_32_36 : arf 49 U49 6 [32, 36] 4 36 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_32_37 : arf 49 U49 6 [32, 37] 4 37 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_32_38 : arf 49 U49 6 [32, 38] 4 38 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_32_39 : arf 49 U49 6 [32, 39] 4 39 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_32_40 : arf 49 U49 6 [32, 40] 4 40 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_32_41 : arf 49 U49 6 [32, 41] 4 41 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_32_42 : arf 49 U49 6 [32, 42] 4 42 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_32_43 : arf 49 U49 6 [32, 43] 4 43 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_32_44 : arf 49 U49 6 [32, 44] 4 44 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_32_45 : arf 49 U49 6 [32, 45] 4 45 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_32_46 : arf 49 U49 6 [32, 46] 4 46 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_32_47 : arf 49 U49 6 [32, 47] 4 47 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_32_48 : arf 49 U49 6 [32, 48] 4 48 = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem q_32 : arf 49 U49 6 [32] 5 32 = true := by
  rw [arf_split]
  exact all_cons_true _ _ _ q_32_32 (all_cons_true _ _ _ q_32_33 (all_cons_true _ _ _ q_32_34 (all_cons_true _ _ _ q_32_35 (all_cons_true _ _ _ q_32_36 (all_cons_true _ _ _ q_32_37 (all_cons_true _ _ _ q_32_38 (all_cons_true _ _ _ q_32_39 (all_cons_true _ _ _ q_32_40 (all_cons_true _ _ _ q_32_41 (all_cons_true _ _ _ q_32_42 (all_cons_true _ _ _ q_32_43 (all_cons_true _ _ _ q_32_44 (all_cons_true _ _ _ q_32_45 (all_cons_true _ _ _ q_32_46 (all_cons_true _ _ _ q_32_47 (all_cons_true _ _ _ q_32_48 (rfl)))))))))))))))))

end Reach49A32

#print axioms Reach49A32.q_32
