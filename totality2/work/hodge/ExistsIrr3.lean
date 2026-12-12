/-
  hodge/ExistsIrr3.lean — T41 cycle 331 (goal G66, Kamiak): balanced irreducible characters of lengths 13 and 14 for
  every m = 462 + 22r and 288 + 12r (APDoubleMore2, d = 11, 12, a = 1). With ExistsIrr/ExistsIrr2: lengths 4–14.
-/
import hodge.APDoubleMore2

namespace ExistsIrr3
open Indecomp


theorem exists_irr13 (r : Nat) :
    ∃ c : List Nat, c.length = 13 ∧ bal (462 + 22 * r) c = true ∧ indec (462 + 22 * r) c = true := by
  have ⟨h1, h2⟩ := APDoubleMore2.d11_both r
  refine ⟨APDoubleMore2.co11.map (APPairIrrGen.ev r), rfl, ?_, ?_⟩
  · rw [show 462 + 22 * r = 231 + 11 * r + (231 + 11 * r) by lib_nat]; exact h1
  · rw [show 462 + 22 * r = 460 + 22 * r + 2 by lib_nat]; exact h2


theorem exists_irr14 (r : Nat) :
    ∃ c : List Nat, c.length = 14 ∧ bal (288 + 12 * r) c = true ∧ indec (288 + 12 * r) c = true := by
  have ⟨h1, h2⟩ := APDoubleMore2.d12_both r
  refine ⟨APDoubleMore2.co12.map (APPairIrrGen.ev r), rfl, ?_, ?_⟩
  · rw [show 288 + 12 * r = 144 + 6 * r + (144 + 6 * r) by lib_nat]; exact h1
  · rw [show 288 + 12 * r = 286 + 12 * r + 2 by lib_nat]; exact h2

end ExistsIrr3

#print axioms ExistsIrr3.exists_irr13
#print axioms ExistsIrr3.exists_irr14
