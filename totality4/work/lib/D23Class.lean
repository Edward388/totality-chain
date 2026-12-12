/-
  lib/D23Class.lean — T46 shared library (G2307, for agent1 T49): the weight-one coefficient D(p) of level 23 at a
  split prime is read off from the class of p.  For a prime p ≥ 7, p ≠ 23, p ∣ t² + t + 6:
    D_four_iff      D(p) = 4  ↔  p is represented by f₀ = x² + xy + 6y²
    D_mtwo_iff      D(p) = −2 ↔  p is represented by f₁ = 2x² + xy + 3y²
  (lib/D23.D_f0, D_f1 and lib/Split23Unique.unique23.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.D23
import lib.Split23Unique

namespace LibD23Class
open LibInt LibGcd LibSplit23 LibD23 LibSplit23Unique

theorem D_four_iff {p : Nat} (hP : LibPrimePow.Prime p) (hp : 7 ≤ p) (h23 : p ≠ 23) (t : Nat)
    (ht : IDv (p : Int) ((t : Int) * t + t + 6)) : Dz p = 4 ↔ ∃ u v : Int, LibSplit23.f0 u v = (p : Int) := by
  have U := unique23 hP hp t ht
  refine ⟨fun hD => ?_, fun ⟨u, v, h⟩ => D_f0 hP h23 h⟩
  cases U.1 with
  | inl h0 => exact h0
  | inr h1 =>
    obtain ⟨u, v, h⟩ := h1
    have e : (4 : Int) = -2 := hD.symm.trans (D_f1 hP h23 h)
    exact absurd e (by decide)

theorem D_mtwo_iff {p : Nat} (hP : LibPrimePow.Prime p) (hp : 7 ≤ p) (h23 : p ≠ 23) (t : Nat)
    (ht : IDv (p : Int) ((t : Int) * t + t + 6)) : Dz p = -2 ↔ ∃ u v : Int, LibSplit23.f1 u v = (p : Int) := by
  have U := unique23 hP hp t ht
  refine ⟨fun hD => ?_, fun ⟨u, v, h⟩ => D_f1 hP h23 h⟩
  cases U.1 with
  | inr h1 => exact h1
  | inl h0 =>
    obtain ⟨u, v, h⟩ := h0
    have e : (-2 : Int) = 4 := hD.symm.trans (D_f0 hP h23 h)
    exact absurd e (by decide)

end LibD23Class

#print axioms LibD23Class.D_four_iff
#print axioms LibD23Class.D_mtwo_iff
