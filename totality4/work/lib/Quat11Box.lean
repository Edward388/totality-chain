/-
  lib/Quat11Box.lean — T46 shared library (G2166, G2167, for agent1 T51/G4 Brandt matrices): coordinate bounds for
  the elements of norm n of the order Λ = ℤ[θ] ⊕ ℤ[θ]j (θ² = θ − 3, j² = −1), and the elements of norm 2.
    nat_split           the Nat form P + 11Q + (R + 11S) = 4n of en(a, b) + en(d, e) = n
    box                 en(a, b) + en(d, e) = n ⇒ |2a + b|² ≤ 4n, 11|b|² ≤ 4n, |2d + e|² ≤ 4n, 11|e|² ≤ 4n
    nat_le_two          A² ≤ 2 ⇒ A ∈ {0, 1}
    en_two              en(a, b) + en(d, e) = 2 ⇒ b = e = 0, a, d ∈ {±1}   (the four elements ±1 ± j)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Quat11Units

namespace LibQuat11Box
open LibQuat11Units

theorem nat_split {a b d e : Int} {n : Nat} (h : en a b + en d e = Int.ofNat n) :
    (2 * a + b).natAbs * (2 * a + b).natAbs + 11 * (b.natAbs * b.natAbs)
      + ((2 * d + e).natAbs * (2 * d + e).natAbs + 11 * (e.natAbs * e.natAbs)) = 4 * n := by
  have h4 : (2 * a + b) * (2 * a + b) + 11 * (b * b) + ((2 * d + e) * (2 * d + e) + 11 * (e * e)) = Int.ofNat (4 * n) := by
    rw [← four_en, ← four_en, show 4 * en a b + 4 * en d e = 4 * (en a b + en d e) by lib_int, h]; rfl
  rw [sqc (2 * a + b), sqc b, sqc (2 * d + e), sqc e] at h4
  exact ofNat_inj h4

/-- **Coordinate box for the elements of norm n.** -/
theorem box {a b d e : Int} {n : Nat} (h : en a b + en d e = Int.ofNat n) :
    (2 * a + b).natAbs * (2 * a + b).natAbs ≤ 4 * n ∧ 11 * (b.natAbs * b.natAbs) ≤ 4 * n
      ∧ (2 * d + e).natAbs * (2 * d + e).natAbs ≤ 4 * n ∧ 11 * (e.natAbs * e.natAbs) ≤ 4 * n := by
  have hs := nat_split h
  generalize (2 * a + b).natAbs * (2 * a + b).natAbs = P at hs ⊢
  generalize 11 * (b.natAbs * b.natAbs) = Q at hs ⊢
  generalize (2 * d + e).natAbs * (2 * d + e).natAbs = R at hs ⊢
  generalize 11 * (e.natAbs * e.natAbs) = T at hs ⊢
  refine ⟨Nat.le.intro (k := Q + (R + T)) ?_, Nat.le.intro (k := P + (R + T)) ?_,
    Nat.le.intro (k := P + Q + T) ?_, Nat.le.intro (k := P + Q + R) ?_⟩ <;> (rw [← hs]; lib_nat)

theorem nat_le_two {A : Nat} (h : A * A ≤ 2) : A = 0 ∨ A = 1 := by
  cases A with
  | zero => exact Or.inl rfl
  | succ k =>
    cases k with
    | zero => exact Or.inr rfl
    | succ m =>
      have h1 : 4 ≤ (m + 2) * (m + 2) := Nat.le.intro (k := m * m + 4 * m)
        (by show 4 + (m * m + 4 * m) = (m + 2) * (m + 2); lib_nat)
      exact absurd (Nat.le_trans h1 h) (by decide)

theorem nat_two {A C : Nat} (h : A * A + C * C = 2) : A = 1 ∧ C = 1 := by
  have hA := nat_le_two (Nat.le.intro (k := C * C) h)
  have hC := nat_le_two (Nat.le.intro (k := A * A) ((Nat.add_comm _ _).trans h))
  cases hA with
  | inl a0 => rw [a0] at h; cases hC with
    | inl c0 => rw [c0] at h; exact absurd h (by decide)
    | inr c1 => rw [c1] at h; exact absurd h (by decide)
  | inr a1 => cases hC with
    | inl c0 => rw [a1, c0] at h; exact absurd h (by decide)
    | inr c1 => exact ⟨a1, c1⟩

/-- **The elements of norm 2 are ±1 ± j.** -/
theorem en_two {a b d e : Int} (h : en a b + en d e = 2) :
    b = 0 ∧ e = 0 ∧ (a = 1 ∨ a = -1) ∧ (d = 1 ∨ d = -1) := by
  obtain ⟨_, hb, _, he⟩ := box (n := 2) h
  have b0 := abs_zero (nat_zero_sq' hb)
  have e0 := abs_zero (nat_zero_sq' he)
  refine ⟨b0, e0, ?_⟩
  rw [b0, e0] at h
  have h1 : a * a + d * d = 2 := by rw [← h]; unfold en; lib_int
  rw [sqc a, sqc d] at h1
  have hN := nat_two (ofNat_inj (m := a.natAbs * a.natAbs + d.natAbs * d.natAbs) (n := 2) h1)
  exact ⟨abs_one hN.1, abs_one hN.2⟩
where
  nat_zero_sq' {B : Nat} (h : 11 * (B * B) ≤ 4 * 2) : B = 0 := by
    cases B with
    | zero => rfl
    | succ k =>
      have h1 : 11 ≤ 11 * ((k + 1) * (k + 1)) := Nat.le.intro (k := 11 * (k * k) + 11 * k + 11 * k)
        (by show 11 + (11 * (k * k) + 11 * k + 11 * k) = 11 * ((k + 1) * (k + 1)); lib_nat)
      exact absurd (Nat.le_trans h1 h) (by decide)

end LibQuat11Box

#print axioms LibQuat11Box.nat_split
#print axioms LibQuat11Box.box
#print axioms LibQuat11Box.nat_two
#print axioms LibQuat11Box.en_two

#print axioms LibQuat11Box.nat_le_two
