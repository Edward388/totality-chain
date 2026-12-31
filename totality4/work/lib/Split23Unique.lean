/-
  lib/Split23Unique.lean — T46 shared library (G2304, for agent1 T49): the class of a split prime is well defined.
  For a prime p ≥ 7 with p ∣ t² + t + 6 (p splits in ℚ(√−23)), p is represented by exactly one of
  f₀ = x² + xy + 6y² and f₁ = 2x² + xy + 3y²  (existence: lib/Split23.rep_of_root23; uniqueness: lib/DisjPQ.disj23).
    unique23     (∃ f₀ = p) ∨ (∃ f₁ = p), and not both
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Split23
import lib.DisjPQ

namespace LibSplit23Unique
open LibInt LibGcd LibSplit23 LibDisjPQ

theorem f0_eq (x y : Int) : LibSplit23.f0 x y = F0 2 3 x y := by unfold LibSplit23.f0 F0; lib_int
theorem f1_eq (x y : Int) : LibSplit23.f1 x y = F1 2 3 x y := by unfold LibSplit23.f1 F1; lib_int

/-- **Exactly one class represents a split prime p ≥ 7.** -/
theorem unique23 {p : Nat} (hP : LibPrimePow.Prime p) (hp : 7 ≤ p) (t : Nat)
    (ht : IDv (p : Int) ((t : Int) * t + t + 6)) :
    ((∃ u v : Int, LibSplit23.f0 u v = (p : Int)) ∨ (∃ u v : Int, LibSplit23.f1 u v = (p : Int))) ∧
    ¬ ((∃ u v : Int, LibSplit23.f0 u v = (p : Int)) ∧ (∃ u v : Int, LibSplit23.f1 u v = (p : Int))) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨u, v, h⟩ := rep_of_root23 hP t ht
    cases h with
    | inl h0 => exact Or.inl ⟨u, v, h0⟩
    | inr h1 => exact Or.inr ⟨u, v, h1⟩
  · intro ⟨⟨a, b, h0⟩, ⟨c, d, h1⟩⟩
    exact disj23 hP.2 hp ((f0_eq a b).symm.trans h0) ((f1_eq c d).symm.trans h1)

end LibSplit23Unique

#print axioms LibSplit23Unique.unique23

#print axioms LibSplit23Unique.f0_eq
#print axioms LibSplit23Unique.f1_eq
