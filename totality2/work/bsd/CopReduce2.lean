/-
  bsd/CopReduce2.lean — T39 (goal G289e-6d): coprime reduction of a square value of a binary quartic from any nonzero
  pair (X₀, Z₀) (bsd/CopReduce from X₀ ≠ 0, plus the swap X ↔ Z), and small helpers.
  Lean 4 core plus bsd/CopReduce.
-/
import bsd.CopReduce

namespace CopReduce2
open LibGcd LibInt SqRes CopReduce

/-! ## Signs and the swap of a binary quartic -/

theorem pm_succ (A : Int) (h : A ≠ 0) : ∃ a : Nat, PM A (a + 1) := by
  obtain ⟨a, ha⟩ := pm_exists A
  cases a with
  | zero =>
    cases ha with
    | inl e => exact absurd e h
    | inr e => exact absurd (e.trans (by lib_int)) h
  | succ a' => exact ⟨a', ha⟩

theorem q4_swap (c0 c1 c2 c3 c4 X Z : Int) : Q4 c0 c1 c2 c3 c4 X Z = Q4 c4 c3 c2 c1 c0 Z X := by
  unfold Q4; lib_int

/-- Coprime reduction from any nonzero pair. -/
theorem cop_reduce2 (c0 c1 c2 c3 c4 X0 Z0 W : Int) (hne : X0 ≠ 0 ∨ Z0 ≠ 0)
    (h : W * W = Q4 c0 c1 c2 c3 c4 X0 Z0) :
    ∃ X Z y u v : Int, u * X + v * Z = 1 ∧ y * y = Q4 c0 c1 c2 c3 c4 X Z := by
  cases hne with
  | inl hx =>
    obtain ⟨x0, hx0⟩ := pm_succ X0 hx
    exact cop_reduce c0 c1 c2 c3 c4 X0 Z0 W x0 hx0 h
  | inr hz =>
    obtain ⟨z0, hz0⟩ := pm_succ Z0 hz
    rw [q4_swap] at h
    obtain ⟨Z, X, y, v, u, hvu, hy⟩ := cop_reduce c4 c3 c2 c1 c0 Z0 X0 W z0 hz0 h
    refine ⟨X, Z, y, u, v, ?_, ?_⟩
    · rw [← hvu]; lib_int
    · rw [hy, q4_swap]

theorem two_ne : (2 : Int) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

theorem cancel4 {A B : Int} (h : 4 * A = 4 * B) : A = B :=
  int_cancel (ofNat_ne_zero (Nat.succ_pos 3)) h

end CopReduce2

#print axioms CopReduce2.pm_succ
#print axioms CopReduce2.q4_swap
#print axioms CopReduce2.cop_reduce2
#print axioms CopReduce2.two_ne
#print axioms CopReduce2.cancel4
