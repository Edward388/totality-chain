/-
  hodge/SeedFamGHAll.lean — T41 cycle 1914 (goal G864 closed): for every m = 36k (k ≥ 1) the seeds
    G(m) = {1, m/6 − 1, 2m/3 + 1, 2m/3 + 2, m − 3},   H(m) = {1, m/3 + 1, 2m/3 + 1, m/2 + 3, m − 6}
  are balanced and indecomposable: hodge/SeedFamGHGen (balance) and hodge/SeedFamGHIndec (indecomposability).
  Lean 4 core; no axioms.
-/
import hodge.SeedFamGHGen
import hodge.SeedFamGHIndec

namespace SeedFamGHAll
open Indecomp SeedFamGH

/-- **G(36k) is a balanced indecomposable seed for every k ≥ 1.** -/
theorem g_seed (k : Nat) (hk : 0 < k) : bal (36 * k) (G k) = true ∧ indec (36 * k) (G k) = true :=
  ⟨SeedFamGHGen.g_bal k hk, SeedFamGHIndec.g_indec k hk⟩

/-- **H(36k) is a balanced indecomposable seed for every k ≥ 1.** -/
theorem h_seed (k : Nat) (hk : 0 < k) : bal (36 * k) (H k) = true ∧ indec (36 * k) (H k) = true :=
  ⟨SeedFamGHGen.h_bal k hk, SeedFamGHIndec.h_indec k hk⟩

end SeedFamGHAll

#print axioms SeedFamGHAll.g_seed
#print axioms SeedFamGHAll.h_seed
