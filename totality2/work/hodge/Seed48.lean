/-
  hodge/Seed48.lean — T41 cycle 798 (goal G510 = G504b): add-and-subtract for the m = 48 seed [1, 17, 27, 36, 39]:
    seed ⊔ [3, 15, 33, 45]  =  [1, 17, 33, 45] ⊔ [3, 15, 27, 36, 39]      (as multisets),
  both right-hand parts being unit twists of family characters (QFam / QFamHalf). Balance of the seed follows by
  cancellation (bal_cancel) from rfl balances of the three family-type pieces. A character relation (odd lengths
  occur), not a statement about cycle classes. Remaining seeds with no relation of this size (|T| ≤ 4, search):
  [1, 16, 25, 38, 40] at m = 48 and [2, 10, 50, 54, 64] at m = 72.

  Lean 4 core plus hodge/QFamHalf (bal_congr), hodge/BalAppend, rfl leaves.
-/
import hodge.QFamHalf

namespace Seed48
open Indecomp HalfGeneral BalAppend QFamHalf

set_option maxRecDepth 100000 in
theorem F1 : bal 48 [1, 17, 33, 45] = true := rfl
set_option maxRecDepth 100000 in
theorem F2 : bal 48 [3, 15, 27, 36, 39] = true := rfl
set_option maxRecDepth 100000 in
theorem T48 : bal 48 [3, 15, 33, 45] = true := rfl

theorem seed48 : bal 48 [1, 17, 27, 36, 39] = true := by
  have big := bal_append _ _ _ F1 F2
  apply bal_cancel _ [3, 15, 33, 45] _ T48
  apply bal_congr _ _ _ _ _ big
  · intro t
    rw [tsum_app, tsum_app]
    show (t * 1) % 48 + ((t * 17) % 48 + ((t * 33) % 48 + ((t * 45) % 48 + 0)))
        + ((t * 3) % 48 + ((t * 15) % 48 + ((t * 27) % 48 + ((t * 36) % 48 + ((t * 39) % 48 + 0)))))
      = (t * 3) % 48 + ((t * 15) % 48 + ((t * 33) % 48 + ((t * 45) % 48 + 0)))
        + ((t * 1) % 48 + ((t * 17) % 48 + ((t * 27) % 48 + ((t * 36) % 48 + ((t * 39) % 48 + 0)))))
    lib_nat
  · rfl

end Seed48

#print axioms Seed48.F1
#print axioms Seed48.F2
#print axioms Seed48.T48
#print axioms Seed48.seed48
