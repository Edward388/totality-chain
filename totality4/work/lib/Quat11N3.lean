/-
  lib/Quat11N3.lean — T46 shared library (G2171, for agent1 T51/G4 Brandt matrix B(3)): the elements of norm 3 of
  the order Λ = ℤ[θ] ⊕ ℤ[θ]j (θ² = θ − 3, j² = −1) are the eight elements with
      |2a + b| = |b| = 1, d = e = 0     or     a = b = 0, |2d + e| = |e| = 1.
    abs_two             |2d| = 2|d|
    two_ne_one          2k ≠ 1 (Nat)
    nat_le_one'         11 B² ≤ 12 ⇒ B ∈ {0, 1}
    add_cancel, sq_one  x + k = y + k ⇒ x = y;  X² = 1 ⇒ X = 1
    nat_three           A² + C² ≠ 3
    en_three            the characterization above
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Quat11Box

namespace LibQuat11N3
open LibQuat11Units LibQuat11Box

theorem abs_two : ∀ d : Int, (2 * d).natAbs = 2 * d.natAbs
  | .ofNat _ => rfl
  | .negSucc _ => rfl

theorem two_ne_one : ∀ {k : Nat}, 2 * k = 1 → False
  | 0, h => Nat.noConfusion h
  | k + 1, h => Nat.noConfusion (Nat.succ.inj (show Nat.succ (Nat.succ (2 * k)) = Nat.succ 0 from h))

theorem nat_le_one' {B : Nat} (h : 11 * (B * B) ≤ 4 * 3) : B = 0 ∨ B = 1 := by
  cases B with
  | zero => exact Or.inl rfl
  | succ k =>
    cases k with
    | zero => exact Or.inr rfl
    | succ m =>
      have h1 : 44 ≤ 11 * ((m + 2) * (m + 2)) := Nat.le.intro (k := 11 * (m * m) + 44 * m)
        (by show 44 + (11 * (m * m) + 44 * m) = 11 * ((m + 2) * (m + 2)); lib_nat)
      exact absurd (Nat.le_trans h1 h) (by decide)

theorem nat_le_three {A : Nat} (h : A * A ≤ 3) : A = 0 ∨ A = 1 := by
  cases A with
  | zero => exact Or.inl rfl
  | succ k =>
    cases k with
    | zero => exact Or.inr rfl
    | succ m =>
      have h1 : 4 ≤ (m + 2) * (m + 2) := Nat.le.intro (k := m * m + 4 * m)
        (by show 4 + (m * m + 4 * m) = (m + 2) * (m + 2); lib_nat)
      exact absurd (Nat.le_trans h1 h) (by decide)

theorem nat_three {A C : Nat} (h : A * A + C * C = 3) : False := by
  have hA := nat_le_three (Nat.le.intro (k := C * C) h)
  have hC := nat_le_three (Nat.le.intro (k := A * A) ((Nat.add_comm _ _).trans h))
  cases hA with
  | inl a => cases hC with
    | inl c => rw [a, c] at h; exact absurd h (by decide)
    | inr c => rw [a, c] at h; exact absurd h (by decide)
  | inr a => cases hC with
    | inl c => rw [a, c] at h; exact absurd h (by decide)
    | inr c => rw [a, c] at h; exact absurd h (by decide)

/-- x + k = y + k ⇒ x = y (by Nat.succ.inj, avoiding Nat.add_right_cancel) -/
theorem add_cancel : ∀ (k : Nat) {x y : Nat}, x + k = y + k → x = y
  | 0, _, _, h => h
  | k + 1, _, _, h => add_cancel k (Nat.succ.inj h)

theorem sq_one {X : Nat} (h : X * X = 1) : X = 1 := by
  cases nat_le_three (Nat.le_of_eq (h.trans rfl) |> fun h' => Nat.le_trans h' (by decide : 1 ≤ 3)) with
  | inl z => rw [z] at h; exact absurd h (by decide)
  | inr o => exact o

/-- one side: B = 1, E = 0 forces |2a + b| = 1 and d = 0 -/
theorem side {P R : Nat} {d : Int} (hR : R = 2 * d.natAbs * (2 * d.natAbs)) (hP : ∃ X, P = X * X)
    (h : P + 11 * (1 * 1) + (R + 11 * (0 * 0)) = 4 * 3) : P = 1 ∧ d = 0 := by
  obtain ⟨X, hX⟩ := hP
  have h1 : X * X + 2 * d.natAbs * (2 * d.natAbs) = 1 := by
    rw [← hX, ← hR]
    have : P + R + 11 = 1 + 11 := by rw [← show P + 11 * (1 * 1) + (R + 11 * (0 * 0)) = P + R + 11 by lib_nat]; exact h
    exact add_cancel 11 this
  cases nat_one h1 with
  | inl h2 => exact ⟨by rw [hX]; exact (show X * X = 1 by rw [h2.1]), abs_zero (by
      cases hd : d.natAbs with
      | zero => rfl
      | succ k => rw [hd] at h2; exact Nat.noConfusion (show Nat.succ (2 * k + 1) = 0 from h2.2))⟩
  | inr h2 => exact absurd h2.2 (fun h => two_ne_one h)

/-- **The elements of norm 3.** -/
theorem en_three {a b d e : Int} (h : en a b + en d e = 3) :
    ((2 * a + b).natAbs = 1 ∧ b.natAbs = 1 ∧ d = 0 ∧ e = 0) ∨ (a = 0 ∧ b = 0 ∧ (2 * d + e).natAbs = 1 ∧ e.natAbs = 1) := by
  have hs := nat_split (n := 3) h
  obtain ⟨_, hb, _, he⟩ := box (n := 3) h
  cases nat_le_one' hb with
  | inl b0 =>
    cases nat_le_one' he with
    | inl e0 =>
      exfalso
      have bz := abs_zero b0; have ez := abs_zero e0
      rw [bz, ez] at h
      have h1 : a * a + d * d = 3 := by rw [← h]; unfold en; lib_int
      rw [sqc a, sqc d] at h1
      exact nat_three (ofNat_inj (m := a.natAbs * a.natAbs + d.natAbs * d.natAbs) (n := 3) h1)
    | inr e1 =>
      have bz := abs_zero b0
      rw [b0, e1] at hs
      rw [bz, show 2 * a + 0 = 2 * a by lib_int, abs_two] at hs
      have hs' : (2 * d + e).natAbs * (2 * d + e).natAbs + 11 * (1 * 1) + (2 * a.natAbs * (2 * a.natAbs) + 11 * (0 * 0)) = 4 * 3 := by
        rw [← hs]; lib_nat
      obtain ⟨hP, a0⟩ := side rfl ⟨_, rfl⟩ hs'
      exact Or.inr ⟨a0, bz, sq_one hP, e1⟩
  | inr b1 =>
    cases nat_le_one' he with
    | inl e0 =>
      have ez := abs_zero e0
      rw [b1, e0] at hs
      rw [ez, show 2 * d + 0 = 2 * d by lib_int, abs_two] at hs
      obtain ⟨hP, d0⟩ := side rfl ⟨_, rfl⟩ hs
      exact Or.inl ⟨sq_one hP, b1, d0, ez⟩
    | inr e1 =>
      rw [b1, e1] at hs
      exfalso
      have : 22 ≤ 4 * 3 := Nat.le.intro (k := (2 * a + b).natAbs * (2 * a + b).natAbs + (2 * d + e).natAbs * (2 * d + e).natAbs)
        (by rw [← hs]; lib_nat)
      exact absurd this (by decide)

end LibQuat11N3

#print axioms LibQuat11N3.abs_two
#print axioms LibQuat11N3.two_ne_one
#print axioms LibQuat11N3.add_cancel
#print axioms LibQuat11N3.sq_one
#print axioms LibQuat11N3.nat_three
#print axioms LibQuat11N3.side
#print axioms LibQuat11N3.en_three

#print axioms LibQuat11N3.nat_le_one'
#print axioms LibQuat11N3.nat_le_three
