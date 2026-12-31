/-
  lib/Quat11Units.lean — T46 shared library (G2162, for agent1 T51/G4, automorphism orders of the Brandt classes):
  the units of the order Λ = ℤ[θ] ⊕ ℤ[θ]j (θ² = θ − 3, j² = −1; agent1 lang/Quat11M, lib/QuadT.quat11_*) are
  exactly ±1, ±j.  With en(a, b) = a² + ab + 3b² (the norm of a + bθ, agent1 Euc11.en):
    sqc                 z·z = |z|² as a cast natural number
    four_en             4·en(a, b) = (2a + b)² + 11 b²
    nat_four            A² + 11B² + C² + 11D² = 4 ⇒ B = 0 ∧ D = 0
    nat_one             A² + C² = 1 ⇒ (A, C) = (1, 0) or (0, 1)
    abs_one             |a| = 1 ⇒ a = 1 ∨ a = −1
    en_units            en(a, b) + en(d, e) = 1 ⇒ b = 0, e = 0 and (a, d) ∈ {(±1, 0), (0, ±1)}
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.IntRing

namespace LibQuat11Units

def en (a b : Int) : Int := a * a + a * b + 3 * (b * b)

theorem sqc : ∀ z : Int, z * z = Int.ofNat (z.natAbs * z.natAbs)
  | .ofNat _ => rfl
  | .negSucc _ => rfl

theorem four_en (a b : Int) : 4 * en a b = (2 * a + b) * (2 * a + b) + 11 * (b * b) := by
  unfold en; lib_int

theorem nat_zero_sq {B : Nat} (h : 11 * (B * B) ≤ 4) : B = 0 := by
  cases B with
  | zero => rfl
  | succ k =>
    have h1 : 11 ≤ 11 * ((k + 1) * (k + 1)) := Nat.le.intro (k := 11 * (k * k) + 11 * k + 11 * k)
      (by show 11 + (11 * (k * k) + 11 * k + 11 * k) = 11 * ((k + 1) * (k + 1)); lib_nat)
    exact absurd (Nat.le_trans h1 h) (by decide)

theorem nat_four {A B C D : Nat} (h : A * A + 11 * (B * B) + (C * C + 11 * (D * D)) = 4) : B = 0 ∧ D = 0 := by
  refine ⟨nat_zero_sq (Nat.le.intro (k := A * A + C * C + 11 * (D * D)) ?_), nat_zero_sq (Nat.le.intro (k := A * A + 11 * (B * B) + C * C) ?_)⟩
  · rw [← h]; lib_nat
  · rw [← h]; lib_nat

theorem nat_le_one {A : Nat} (h : A * A ≤ 1) : A = 0 ∨ A = 1 := by
  cases A with
  | zero => exact Or.inl rfl
  | succ k =>
    cases k with
    | zero => exact Or.inr rfl
    | succ m =>
      have h1 : 4 ≤ (m + 2) * (m + 2) := Nat.le.intro (k := m * m + 4 * m)
        (by show 4 + (m * m + 4 * m) = (m + 2) * (m + 2); lib_nat)
      exact absurd (Nat.le_trans h1 h) (by decide)

theorem nat_one {A C : Nat} (h : A * A + C * C = 1) : (A = 1 ∧ C = 0) ∨ (A = 0 ∧ C = 1) := by
  have hA := nat_le_one (Nat.le.intro (k := C * C) h)
  have hC := nat_le_one (Nat.le.intro (k := A * A) ((Nat.add_comm _ _).trans h))
  cases hA with
  | inl a0 =>
    cases hC with
    | inl c0 => rw [a0, c0] at h; exact absurd h (by decide)
    | inr c1 => exact Or.inr ⟨a0, c1⟩
  | inr a1 =>
    cases hC with
    | inl c0 => exact Or.inl ⟨a1, c0⟩
    | inr c1 => rw [a1, c1] at h; exact absurd h (by decide)

theorem abs_zero : ∀ {a : Int}, a.natAbs = 0 → a = 0
  | .ofNat n, h => by have : n = 0 := h; rw [this]; rfl
  | .negSucc _, h => Nat.noConfusion h

theorem abs_one : ∀ {a : Int}, a.natAbs = 1 → a = 1 ∨ a = -1
  | .ofNat n, h => by have : n = 1 := h; rw [this]; exact Or.inl rfl
  | .negSucc n, h => by
    have : n = 0 := Nat.succ.inj h
    rw [this]; exact Or.inr rfl

theorem ofNat_inj {m n : Nat} (h : Int.ofNat m = Int.ofNat n) : m = n := Int.ofNat.inj h

/-- **The units of Λ are ±1, ±j.** -/
theorem en_units {a b d e : Int} (h : en a b + en d e = 1) :
    b = 0 ∧ e = 0 ∧ (((a = 1 ∨ a = -1) ∧ d = 0) ∨ (a = 0 ∧ (d = 1 ∨ d = -1))) := by
  have h4 : (2 * a + b) * (2 * a + b) + 11 * (b * b) + ((2 * d + e) * (2 * d + e) + 11 * (e * e)) = 4 := by
    rw [← four_en, ← four_en, show 4 * en a b + 4 * en d e = 4 * (en a b + en d e) by lib_int, h]; rfl
  rw [sqc (2 * a + b), sqc b, sqc (2 * d + e), sqc e] at h4
  have hN := ofNat_inj (m := (2 * a + b).natAbs * (2 * a + b).natAbs + 11 * (b.natAbs * b.natAbs)
      + ((2 * d + e).natAbs * (2 * d + e).natAbs + 11 * (e.natAbs * e.natAbs))) (n := 4) h4
  obtain ⟨hb, he⟩ := nat_four hN
  have b0 := abs_zero hb
  have e0 := abs_zero he
  refine ⟨b0, e0, ?_⟩
  rw [b0, e0] at h
  have h1 : a * a + d * d = 1 := by rw [← h]; unfold en; lib_int
  rw [sqc a, sqc d] at h1
  have hN1 := ofNat_inj (m := a.natAbs * a.natAbs + d.natAbs * d.natAbs) (n := 1) h1
  cases nat_one hN1 with
  | inl h => exact Or.inl ⟨abs_one h.1, abs_zero h.2⟩
  | inr h => exact Or.inr ⟨abs_zero h.1, abs_one h.2⟩

end LibQuat11Units

#print axioms LibQuat11Units.four_en
#print axioms LibQuat11Units.nat_four
#print axioms LibQuat11Units.nat_one
#print axioms LibQuat11Units.abs_one
#print axioms LibQuat11Units.en_units

#print axioms LibQuat11Units.sqc
#print axioms LibQuat11Units.nat_zero_sq
#print axioms LibQuat11Units.nat_le_one
#print axioms LibQuat11Units.abs_zero
#print axioms LibQuat11Units.ofNat_inj
