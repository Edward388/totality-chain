/-
  T114. found/HOIL — higher-order intuitionistic logic as a point: the
  simple type model of T205 (types over ι and o in the setoid stem) with no
  condition on Ω.
  * Comprehension (standard, T142) and extensionality (T205) hold; the
    quantifiers are the adjoints of T73 (reused).
  * Ω is Boolean ⟺ excluded middle — so HOL (T205) = HOIL + the Boolean
    condition, and topos internal languages are HOIL (T64, T73).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.HOL

namespace Found

namespace HOIL

/-- excluded middle from double negation elimination on Ω -/
theorem lem_of_boolean (hB : Prp.Boolean OmegaHA) (p : Prop) : p ∨ ¬ p :=
  hB (p ∨ ¬ p) (fun n => n (Or.inr (fun hp => n (Or.inl hp))))

theorem boolean_iff_lem : Prp.Boolean OmegaHA ↔ ∀ p : Prop, p ∨ ¬ p :=
  ⟨lem_of_boolean, HOL.classical_condition⟩

/-- the intuitionistic part needs no condition: ¬¬(p ∨ ¬p) holds -/
theorem nn_lem (p : Prop) : ¬ ¬ (p ∨ ¬ p) := fun n => n (Or.inr (fun hp => n (Or.inl hp)))

end HOIL

end Found

#print axioms Found.HOIL.lem_of_boolean
#print axioms Found.HOIL.boolean_iff_lem
#print axioms Found.HOIL.nn_lem
