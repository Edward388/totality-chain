/-
  ym/SliceRefl — T45C-g5 step b2: the time reflection and the time translation on the time slices of the periodic
  box with T = 2K + 2 slices (H = K + 1).  The translation is s = rho (2K + 1) of ym/TimeShift (c ↦ c + 1, last ↦ 0).
  The time-like mirror relation is t + u + 1 = T, the space-like one t + u = T or t = u = 0 (TorusRefl.tp, sp; the
  planes 0 and H are fixed).  Both relations satisfy
      R(s t, u) ⇒ R(t, s u),
  i.e. θ ∘ τ = τ⁻¹ ∘ θ on the slices, the identity behind ⟨θ(τ_a F) · τ_b G⟩ = ⟨θF · τ_{a+b} G⟩.
    comm_t     time-like links
    comm_s     space-like links
  Lean 4 core only, no axioms.
-/
import ym.TimeShift

namespace SliceRefl

open TimeShift

/-- the space-like mirror relation of the slices of a box with 2K + 2 slices -/
def Rs (K t u : Nat) : Prop := t + u = 2 * K + 2 ∨ (t = 0 ∧ u = 0)

theorem two_mul_succ (K : Nat) : 2 * K + 2 = (2 * K + 1) + 1 := rfl

theorem cancel1 {a b : Nat} (h : a + 1 = b + 1) : a = b := Nat.succ.inj h

theorem le_of_sum {t u n : Nat} (h : t + u = n) : u ≤ n := h ▸ Nat.le_add_left u t

/-- **time-like links: θ τ = τ⁻¹ θ** -/
theorem comm_t (K t u : Nat) (ht : t < 2 * K + 2) (e : rho (2 * K + 1) t + u + 1 = 2 * K + 2) :
    t + rho (2 * K + 1) u + 1 = 2 * K + 2 := by
  obtain ⟨ilt, ieq, _⟩ := rho_all (2 * K + 1)
  cases Nat.lt_or_ge t (2 * K + 1) with
  | inl h =>
    rw [ilt t h] at e
    -- t + 1 + u + 1 = 2K + 2  ⇒  t + u = 2K
    have e1 : t + u = 2 * K := by
      have e2 : (t + u) + 1 + 1 = 2 * K + 1 + 1 := by
        rw [show (t + u) + 1 + 1 = t + 1 + u + 1 by
          rw [Nat.add_assoc t u 1, Nat.add_comm u 1, ← Nat.add_assoc]]
        exact e
      exact cancel1 (cancel1 e2)
    have hu : u < 2 * K + 1 := Nat.lt_succ_of_le (le_of_sum e1)
    rw [ilt u hu]
    show t + (u + 1) + 1 = 2 * K + 1 + 1
    rw [← Nat.add_assoc t u 1, e1]
  | inr h =>
    have et : t = 2 * K + 1 := Nat.le_antisymm (Nat.le_of_lt_succ ht) h
    rw [et, ieq, Nat.zero_add] at e
    have eu : u = 2 * K + 1 := cancel1 (b := 2 * K + 1) e
    rw [et, eu, ieq]

/-- **space-like links: θ τ = τ⁻¹ θ** -/
theorem comm_s (K t u : Nat) (ht : t < 2 * K + 2) (hu : u < 2 * K + 2) (e : Rs K (rho (2 * K + 1) t) u) :
    Rs K t (rho (2 * K + 1) u) := by
  obtain ⟨ilt, ieq, _⟩ := rho_all (2 * K + 1)
  unfold Rs at e ⊢
  cases Nat.lt_or_ge t (2 * K + 1) with
  | inl h =>
    rw [ilt t h] at e
    cases e with
    | inr e0 => exact Nat.noConfusion e0.1
    | inl e1 =>
      have e2 : t + u = 2 * K + 1 := by
        apply cancel1
        rw [show t + u + 1 = t + 1 + u by rw [Nat.add_assoc, Nat.add_comm u 1, ← Nat.add_assoc]]
        exact e1
      cases Nat.lt_or_ge u (2 * K + 1) with
      | inl hu' =>
        rw [ilt u hu']
        left
        show t + (u + 1) = 2 * K + 1 + 1
        rw [← Nat.add_assoc, e2]
      | inr hu' =>
        have eu : u = 2 * K + 1 := Nat.le_antisymm (Nat.le_of_lt_succ hu) hu'
        rw [eu] at e2
        have t0 : t = 0 := TorusIdx.add_right_cancel' (2 * K + 1) (e2.trans (Nat.zero_add _).symm)
        rw [eu, ieq]
        exact Or.inr ⟨t0, rfl⟩
  | inr h =>
    have et : t = 2 * K + 1 := Nat.le_antisymm (Nat.le_of_lt_succ ht) h
    rw [et, ieq] at e
    cases e with
    | inl e1 =>
      rw [Nat.zero_add] at e1
      rw [e1] at hu
      exact absurd hu (Nat.lt_irrefl _)
    | inr e0 =>
      rw [e0.2, ilt 0 (Nat.succ_pos _), et]
      exact Or.inl rfl

end SliceRefl

#print axioms SliceRefl.comm_t
#print axioms SliceRefl.comm_s
