/-
  hodge/ExistsIrr2.lean — T41 cycle 312 (goal G50): balanced irreducible characters of lengths 9, 11, 12 for every
  m = 182 + 14r, 306 + 18r, 200 + 10r (APDoubleMore, a = 1). With ExistsIrr: lengths 4–12 all covered; 13, 14
  (d = 11, 12: APDoubleMore2, Kamiak).
-/
import hodge.APDoubleMore

namespace ExistsIrr2
open Indecomp


theorem exists_irr9 (r : Nat) :
    ∃ c : List Nat, c.length = 9 ∧ bal (182 + 14 * r) c = true ∧ indec (182 + 14 * r) c = true := by
  have ⟨h1, h2⟩ := APDoubleMore.d7_both r
  refine ⟨APDoubleMore.co7.map (APPairIrrGen.ev r), rfl, ?_, ?_⟩
  · rw [show 182 + 14 * r = 91 + 7 * r + (91 + 7 * r) by lib_nat]; exact h1
  · rw [show 182 + 14 * r = 180 + 14 * r + 2 by lib_nat]; exact h2


theorem exists_irr11 (r : Nat) :
    ∃ c : List Nat, c.length = 11 ∧ bal (306 + 18 * r) c = true ∧ indec (306 + 18 * r) c = true := by
  have ⟨h1, h2⟩ := APDoubleMore.d9_both r
  refine ⟨APDoubleMore.co9.map (APPairIrrGen.ev r), rfl, ?_, ?_⟩
  · rw [show 306 + 18 * r = 153 + 9 * r + (153 + 9 * r) by lib_nat]; exact h1
  · rw [show 306 + 18 * r = 304 + 18 * r + 2 by lib_nat]; exact h2


theorem exists_irr12 (r : Nat) :
    ∃ c : List Nat, c.length = 12 ∧ bal (200 + 10 * r) c = true ∧ indec (200 + 10 * r) c = true := by
  have ⟨h1, h2⟩ := APDoubleMore.d10_both r
  refine ⟨APDoubleMore.co10.map (APPairIrrGen.ev r), rfl, ?_, ?_⟩
  · rw [show 200 + 10 * r = 100 + 5 * r + (100 + 5 * r) by lib_nat]; exact h1
  · rw [show 200 + 10 * r = 198 + 10 * r + 2 by lib_nat]; exact h2

end ExistsIrr2

#print axioms ExistsIrr2.exists_irr9
#print axioms ExistsIrr2.exists_irr11
#print axioms ExistsIrr2.exists_irr12
