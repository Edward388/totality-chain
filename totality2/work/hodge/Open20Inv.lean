/-
  hodge/Open20Inv.lean — T41 cycle 840 (goal G550): the m = 20 open orbit [1, 1, 6, 17, 17, 18] (Open20) is not a
  unit twist of a length-6 family member: the length-6 members at m = 20 are QFam(q = 5, k = 4) (5 entries in one
  class mod 4 after any twist, FamInvariant.orbit_class) and QFamHalf(q = 4, k = 5) (4 entries in one class mod 5),
  while the orbit has at most 4 entries per class mod 4 and at most 3 per class mod 5 (rfl). (Kamiak a2_seed also
  found no add-and-subtract relation for the residual m = 48, 72 seeds up to |T| = 6.)

  Lean 4 core plus hodge/FamInvariant (maxClass), rfl.
-/
import hodge.FamInvariant

namespace Open20Inv
open FamInvariant

theorem cls4 : maxClass 4 [1, 1, 6, 17, 17, 18] = 4 := rfl
theorem cls5 : maxClass 5 [1, 1, 6, 17, 17, 18] = 3 := rfl

end Open20Inv

#print axioms Open20Inv.cls4
#print axioms Open20Inv.cls5
