/-
  lib/Quat11Orb3.lean — T46 shared library (G2176, for agent1 T51/G4 Brandt matrix B(3)): the eight elements of
  norm 3 of Λ = ℤ[θ] ⊕ ℤ[θ]j (θ² = θ − 3, j² = −1) form exactly two orbits under left multiplication by the units
  ±1, ±j, represented by θ and θ − 1 — two principal left ideals of norm 3 (agent1 E1b-ii: B₁₁(3) = 2).
    two_mul_zero        2z = 0 ⇒ z = 0
    solve_a             |2a + b| = 1, b = ±1 ⇒ the two values of a
    three_assoc         en(a, b) + en(d, e) = 3 ⇒ ∃ u ∈ {±1, ±j}, ∃ r ∈ {θ, θ − 1}, x = u r
    orbits_distinct     u θ ≠ θ − 1 for every unit u
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Quat11Assoc
import lib.Quat11N3

namespace LibQuat11Orb3
open DetChain LibCDQuat LibQuadT LibQuat11Units LibQuat11Box LibQuat11N3 LibQuat11Assoc

theorem two_mul_zero {z : Int} (h : 2 * z = 0) : z = 0 := by
  have h1 : 2 * z.natAbs = 0 := by rw [← abs_two, h]; rfl
  apply abs_zero
  cases hz : z.natAbs with
  | zero => rfl
  | succ k => rw [hz] at h1; exact Nat.noConfusion (show Nat.succ (2 * k + 1) = 0 from h1)

theorem solve_a {a b : Int} (h : (2 * a + b).natAbs = 1) (hb : b.natAbs = 1) :
    (b = 1 ∧ (a = 0 ∨ a = -1)) ∨ (b = -1 ∧ (a = 0 ∨ a = 1)) := by
  cases abs_one hb with
  | inl b1 =>
    refine Or.inl ⟨b1, ?_⟩
    rw [b1] at h
    cases abs_one h with
    | inl e => exact Or.inl (two_mul_zero (by rw [show 2 * a = 2 * a + 1 - 1 by lib_int, e]; rfl))
    | inr e =>
      have := two_mul_zero (z := a + 1) (by rw [show 2 * (a + 1) = 2 * a + 1 + 1 by lib_int, e]; rfl)
      exact Or.inr (by rw [show a = a + 1 - 1 by lib_int, this]; rfl)
  | inr b1 =>
    refine Or.inr ⟨b1, ?_⟩
    rw [b1] at h
    cases abs_one h with
    | inl e =>
      have := two_mul_zero (z := a - 1) (by rw [show 2 * (a - 1) = 2 * a + -1 - 1 by lib_int, e]; rfl)
      exact Or.inr (by rw [show a = a - 1 + 1 by lib_int, this]; rfl)
    | inr e => exact Or.inl (two_mul_zero (by rw [show 2 * a = 2 * a + -1 + 1 by lib_int, e]; rfl))

def th : (Int × Int) × (Int × Int) := (((0 : Int), (1 : Int)), ((0 : Int), (0 : Int)))
def th1 : (Int × Int) × (Int × Int) := (((-1 : Int), (1 : Int)), ((0 : Int), (0 : Int)))
def reps : List ((Int × Int) × (Int × Int)) := [th, th1]

theorem m0 : uni.get ⟨0, by decide⟩ ∈ uni := List.Mem.head _
theorem m1 : uni.get ⟨1, by decide⟩ ∈ uni := List.Mem.tail _ (List.Mem.head _)
theorem m2 : uni.get ⟨2, by decide⟩ ∈ uni := List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
theorem m3 : uni.get ⟨3, by decide⟩ ∈ uni := List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
theorem r0 : th ∈ reps := List.Mem.head _
theorem r1 : th1 ∈ reps := List.Mem.tail _ (List.Mem.head _)

/-- **Every element of norm 3 is a unit times θ or θ − 1.** -/
theorem three_assoc {a b d e : Int} (h : en a b + en d e = 3) :
    ∃ u, u ∈ uni ∧ ∃ r, r ∈ reps ∧ ((a, b), (d, e)) = qm L11 cc u r := by
  cases en_three h with
  | inl hh =>
    obtain ⟨h1, h2, d0, e0⟩ := hh
    rw [d0, e0]
    cases solve_a h1 h2 with
    | inl c => obtain ⟨b1, ha⟩ := c; rw [b1]; cases ha with
      | inl a0 => rw [a0]; exact ⟨_, m0, _, r0, by decide⟩
      | inr a0 => rw [a0]; exact ⟨_, m0, _, r1, by decide⟩
    | inr c => obtain ⟨b1, ha⟩ := c; rw [b1]; cases ha with
      | inl a0 => rw [a0]; exact ⟨_, m1, _, r0, by decide⟩
      | inr a0 => rw [a0]; exact ⟨_, m1, _, r1, by decide⟩
  | inr hh =>
    obtain ⟨a0, b0, h1, h2⟩ := hh
    rw [a0, b0]
    cases solve_a h1 h2 with
    | inl c => obtain ⟨e1, hd⟩ := c; rw [e1]; cases hd with
      | inl d0 => rw [d0]; exact ⟨_, m3, _, r1, by decide⟩
      | inr d0 => rw [d0]; exact ⟨_, m3, _, r0, by decide⟩
    | inr c => obtain ⟨e1, hd⟩ := c; rw [e1]; cases hd with
      | inl d0 => rw [d0]; exact ⟨_, m2, _, r1, by decide⟩
      | inr d0 => rw [d0]; exact ⟨_, m2, _, r0, by decide⟩

/-- **θ and θ − 1 lie in different unit orbits.** -/
theorem orbits_distinct : ∀ u, u ∈ uni → qm L11 cc u th ≠ th1 := by
  intro u hu
  cases hu with
  | head => decide
  | tail _ h => cases h with
    | head => decide
    | tail _ h => cases h with
      | head => decide
      | tail _ h => cases h with
        | head => decide
        | tail _ h => nomatch h

end LibQuat11Orb3

#print axioms LibQuat11Orb3.two_mul_zero
#print axioms LibQuat11Orb3.solve_a
#print axioms LibQuat11Orb3.three_assoc
#print axioms LibQuat11Orb3.orbits_distinct

#print axioms LibQuat11Orb3.m0
#print axioms LibQuat11Orb3.m1
#print axioms LibQuat11Orb3.m2
#print axioms LibQuat11Orb3.m3
#print axioms LibQuat11Orb3.r0
#print axioms LibQuat11Orb3.r1
