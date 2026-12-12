/-
  hodge/Reach49.lean — T41 cycle 192: inductive structure with the Aoki–Shioda standard characters as extra base
  covers every Hodge character of length 6 (X_49^4) for m = 49 = 7².

  Lean 4 core plus hodge/Reach49Defs (arf, arf_split, top) and the 48 files hodge/R49/A<a>.lean (first entry a, split
  adaptively until each rfl piece has ≤ 20000 lists; Kamiak). allReach 49 U49 6 is FermatInductive3m49's statement
  in one theorem.
-/
import hodge.R49.A1
import hodge.R49.A2
import hodge.R49.A3
import hodge.R49.A4
import hodge.R49.A5
import hodge.R49.A6
import hodge.R49.A7
import hodge.R49.A8
import hodge.R49.A9
import hodge.R49.A10
import hodge.R49.A11
import hodge.R49.A12
import hodge.R49.A13
import hodge.R49.A14
import hodge.R49.A15
import hodge.R49.A16
import hodge.R49.A17
import hodge.R49.A18
import hodge.R49.A19
import hodge.R49.A20
import hodge.R49.A21
import hodge.R49.A22
import hodge.R49.A23
import hodge.R49.A24
import hodge.R49.A25
import hodge.R49.A26
import hodge.R49.A27
import hodge.R49.A28
import hodge.R49.A29
import hodge.R49.A30
import hodge.R49.A31
import hodge.R49.A32
import hodge.R49.A33
import hodge.R49.A34
import hodge.R49.A35
import hodge.R49.A36
import hodge.R49.A37
import hodge.R49.A38
import hodge.R49.A39
import hodge.R49.A40
import hodge.R49.A41
import hodge.R49.A42
import hodge.R49.A43
import hodge.R49.A44
import hodge.R49.A45
import hodge.R49.A46
import hodge.R49.A47
import hodge.R49.A48

namespace Reach49All
open Reach49

theorem reach49 : allReach 49 U49 6 = true := by
  rw [top, arf_split]
  exact all_cons_true _ _ _ Reach49A1.q_1 (all_cons_true _ _ _ Reach49A2.q_2 (all_cons_true _ _ _ Reach49A3.q_3 (all_cons_true _ _ _ Reach49A4.q_4 (all_cons_true _ _ _ Reach49A5.q_5 (all_cons_true _ _ _ Reach49A6.q_6 (all_cons_true _ _ _ Reach49A7.q_7 (all_cons_true _ _ _ Reach49A8.q_8 (all_cons_true _ _ _ Reach49A9.q_9 (all_cons_true _ _ _ Reach49A10.q_10 (all_cons_true _ _ _ Reach49A11.q_11 (all_cons_true _ _ _ Reach49A12.q_12 (all_cons_true _ _ _ Reach49A13.q_13 (all_cons_true _ _ _ Reach49A14.q_14 (all_cons_true _ _ _ Reach49A15.q_15 (all_cons_true _ _ _ Reach49A16.q_16 (all_cons_true _ _ _ Reach49A17.q_17 (all_cons_true _ _ _ Reach49A18.q_18 (all_cons_true _ _ _ Reach49A19.q_19 (all_cons_true _ _ _ Reach49A20.q_20 (all_cons_true _ _ _ Reach49A21.q_21 (all_cons_true _ _ _ Reach49A22.q_22 (all_cons_true _ _ _ Reach49A23.q_23 (all_cons_true _ _ _ Reach49A24.q_24 (all_cons_true _ _ _ Reach49A25.q_25 (all_cons_true _ _ _ Reach49A26.q_26 (all_cons_true _ _ _ Reach49A27.q_27 (all_cons_true _ _ _ Reach49A28.q_28 (all_cons_true _ _ _ Reach49A29.q_29 (all_cons_true _ _ _ Reach49A30.q_30 (all_cons_true _ _ _ Reach49A31.q_31 (all_cons_true _ _ _ Reach49A32.q_32 (all_cons_true _ _ _ Reach49A33.q_33 (all_cons_true _ _ _ Reach49A34.q_34 (all_cons_true _ _ _ Reach49A35.q_35 (all_cons_true _ _ _ Reach49A36.q_36 (all_cons_true _ _ _ Reach49A37.q_37 (all_cons_true _ _ _ Reach49A38.q_38 (all_cons_true _ _ _ Reach49A39.q_39 (all_cons_true _ _ _ Reach49A40.q_40 (all_cons_true _ _ _ Reach49A41.q_41 (all_cons_true _ _ _ Reach49A42.q_42 (all_cons_true _ _ _ Reach49A43.q_43 (all_cons_true _ _ _ Reach49A44.q_44 (all_cons_true _ _ _ Reach49A45.q_45 (all_cons_true _ _ _ Reach49A46.q_46 (all_cons_true _ _ _ Reach49A47.q_47 (all_cons_true _ _ _ Reach49A48.q_48 (rfl))))))))))))))))))))))))))))))))))))))))))))))))

end Reach49All

#print axioms Reach49All.reach49
