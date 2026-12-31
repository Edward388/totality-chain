/-
  lib/Split3159Unique.lean — T46 shared library (G2308, G2309, for agent1 T49): lib/Split23Unique and lib/D23Class for
  discriminants −31 and −59.  For a prime p ≥ 7:
    unique31     p ∣ t² + t + 8  ⇒ exactly one of x² + xy + 8y², 2x² + xy + 4y² represents p
    unique59     p ∣ t² + t + 15 ⇒ exactly one of x² + xy + 15y², 3x² + xy + 5y² represents p
    D31_four_iff, D31_mtwo_iff   (p ≠ 31) D₃₁(p) = 4 ↔ f₀ represents p,  D₃₁(p) = −2 ↔ f₁ represents p
  (existence: lib/Split31.rep_of_root31, lib/Split59.rep_of_root59; uniqueness: lib/DisjPQ.disj31, disj59;
   coefficients: lib/D31.D_f0, D_f1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Split31
import lib.Split59
import lib.D31
import lib.DisjPQ

namespace LibSplit3159Unique
open LibInt LibGcd LibDisjPQ

theorem f0_31 (x y : Int) : LibPair31A.f0 x y = F0 2 4 x y := by unfold LibPair31A.f0 F0; lib_int
theorem f1_31 (x y : Int) : LibPair31A.f1 x y = F1 2 4 x y := by unfold LibPair31A.f1 F1; lib_int
theorem f0_59 (x y : Int) : LibSplit59.f0 x y = F0 3 5 x y := by unfold LibSplit59.f0 F0; lib_int
theorem f1_59 (x y : Int) : LibSplit59.f1 x y = F1 3 5 x y := by unfold LibSplit59.f1 F1; lib_int

/-- **disc −31: exactly one class represents a split prime p ≥ 7.** -/
theorem unique31 {p : Nat} (hP : LibPrimePow.Prime p) (hp : 7 ≤ p) (t : Nat)
    (ht : IDv (p : Int) ((t : Int) * t + t + 8)) :
    ((∃ u v : Int, LibPair31A.f0 u v = (p : Int)) ∨ (∃ u v : Int, LibPair31A.f1 u v = (p : Int))) ∧
    ¬ ((∃ u v : Int, LibPair31A.f0 u v = (p : Int)) ∧ (∃ u v : Int, LibPair31A.f1 u v = (p : Int))) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨u, v, h⟩ := LibSplit31.rep_of_root31 hP t ht
    cases h with
    | inl h0 => exact Or.inl ⟨u, v, h0⟩
    | inr h1 => exact Or.inr ⟨u, v, h1⟩
  · intro ⟨⟨a, b, h0⟩, ⟨c, d, h1⟩⟩
    exact disj31 hP.2 hp ((f0_31 a b).symm.trans h0) ((f1_31 c d).symm.trans h1)

/-- **disc −59: exactly one class represents a split prime p ≥ 7.** -/
theorem unique59 {p : Nat} (hP : LibPrimePow.Prime p) (hp : 7 ≤ p) (t : Nat)
    (ht : IDv (p : Int) ((t : Int) * t + t + 15)) :
    ((∃ u v : Int, LibSplit59.f0 u v = (p : Int)) ∨ (∃ u v : Int, LibSplit59.f1 u v = (p : Int))) ∧
    ¬ ((∃ u v : Int, LibSplit59.f0 u v = (p : Int)) ∧ (∃ u v : Int, LibSplit59.f1 u v = (p : Int))) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨u, v, h⟩ := LibSplit59.rep_of_root59 hP t ht
    cases h with
    | inl h0 => exact Or.inl ⟨u, v, h0⟩
    | inr h1 => exact Or.inr ⟨u, v, h1⟩
  · intro ⟨⟨a, b, h0⟩, ⟨c, d, h1⟩⟩
    exact disj59 hP.2 hp ((f0_59 a b).symm.trans h0) ((f1_59 c d).symm.trans h1)

theorem D31_four_iff {p : Nat} (hP : LibPrimePow.Prime p) (hp : 7 ≤ p) (h31 : p ≠ 31) (t : Nat)
    (ht : IDv (p : Int) ((t : Int) * t + t + 8)) :
    LibD31.Dz p = 4 ↔ ∃ u v : Int, LibPair31A.f0 u v = (p : Int) := by
  have U := unique31 hP hp t ht
  refine ⟨fun hD => ?_, fun ⟨u, v, h⟩ => LibD31.D_f0 hP h31 h⟩
  cases U.1 with
  | inl h0 => exact h0
  | inr h1 =>
    obtain ⟨u, v, h⟩ := h1
    exact absurd (hD.symm.trans (LibD31.D_f1 hP h31 h)) (by decide)

theorem D31_mtwo_iff {p : Nat} (hP : LibPrimePow.Prime p) (hp : 7 ≤ p) (h31 : p ≠ 31) (t : Nat)
    (ht : IDv (p : Int) ((t : Int) * t + t + 8)) :
    LibD31.Dz p = -2 ↔ ∃ u v : Int, LibPair31A.f1 u v = (p : Int) := by
  have U := unique31 hP hp t ht
  refine ⟨fun hD => ?_, fun ⟨u, v, h⟩ => LibD31.D_f1 hP h31 h⟩
  cases U.1 with
  | inr h1 => exact h1
  | inl h0 =>
    obtain ⟨u, v, h⟩ := h0
    exact absurd (hD.symm.trans (LibD31.D_f0 hP h31 h)) (by decide)

end LibSplit3159Unique

#print axioms LibSplit3159Unique.unique31
#print axioms LibSplit3159Unique.unique59
#print axioms LibSplit3159Unique.D31_four_iff
#print axioms LibSplit3159Unique.D31_mtwo_iff

#print axioms LibSplit3159Unique.f0_31
#print axioms LibSplit3159Unique.f1_31
#print axioms LibSplit3159Unique.f0_59
#print axioms LibSplit3159Unique.f1_59
