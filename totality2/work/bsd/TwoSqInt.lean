/-
  bsd/TwoSqInt.lean — T39 goal BB-1j-2 (two representations of 4P as a sum of two squares, integer part): for
  integers with A^2 + B^2 = c^2 + d^2 = 4P (P > 0), if P divides both A d - B c and A c + B d then A is one of
  c, -c, d, -d (pin): with A c + B d = P s, A d - B c = P t the identity
      (A c + B d)^2 + (A d - B c)^2 = (A^2 + B^2)(c^2 + d^2)
  gives s^2 + t^2 = 16, so (s, t) is (4, 0), (-4, 0), (0, 4) or (0, -4) (sq16), and
      4P A = c (A c + B d) + d (A d - B c)
  finishes. No primes here: the divisibility comes from Z/p (bsd/CastDvd).
    zero_of_nn, nn_cancel, mul_cancel    cancellation by a positive integer
    ge5, big, nat16, abs_sq, sq16        s^2 + t^2 = 16
    fin, pin                             the statement
  Lean 4 core plus lib/IntRing. Proofs by hand.
-/
import lib.IntRing

namespace TwoSqInt
open LibInt

theorem zero_of_nn {z : Int} (h1 : Int.NonNeg z) (h2 : Int.NonNeg (-z)) : z = 0 := by
  cases z with
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j => cases h2
  | negSucc j => cases h1

theorem nn_cancel (n : Nat) (z : Int) (h : Int.NonNeg (Int.ofNat (Nat.succ n) * z)) : Int.NonNeg z := by
  cases z with
  | ofNat j => exact Int.NonNeg.mk j
  | negSucc j => cases h

/-- **Cancellation by a positive integer.** -/
theorem mul_cancel (n : Nat) (z : Int) (h : Int.ofNat (n + 1) * z = 0) : z = 0 := by
  have h1 : Int.NonNeg (Int.ofNat (Nat.succ n) * z) := by
    show Int.NonNeg (Int.ofNat (n + 1) * z)
    rw [h]
    exact Int.NonNeg.mk 0
  have h2 : Int.NonNeg (Int.ofNat (Nat.succ n) * -z) := by
    show Int.NonNeg (Int.ofNat (n + 1) * -z)
    have e : Int.ofNat (n + 1) * -z = -(Int.ofNat (n + 1) * z) := by
      generalize Int.ofNat (n + 1) = P
      lib_int
    rw [e, h]
    exact Int.NonNeg.mk 0
  exact zero_of_nn (nn_cancel n z h1) (nn_cancel n (-z) h2)

theorem ge5 (n : Nat) : 17 ≤ (n + 5) * (n + 5) := by
  have e : (n + 5) * (n + 5) = (n * n + 10 * n + 8) + 17 := by lib_nat
  rw [e]
  exact Nat.le_add_left 17 _

theorem big (x y : Nat) (hxy : 17 ≤ x ∨ 17 ≤ y) (h : x + y = 16) : False := by
  have t : 17 ≤ x + y := by
    cases hxy with
    | inl hx => exact Nat.le_trans hx (Nat.le_add_right x y)
    | inr hy => exact Nat.le_trans hy (Nat.le_add_left y x)
  rw [h] at t
  exact Nat.not_succ_le_self 16 t

/-- **a^2 + b^2 = 16 over the naturals.** -/
theorem nat16 : ∀ a b : Nat, a * a + b * b = 16 → (b = 0 ∧ a = 4) ∨ (a = 0 ∧ b = 4)
  | 0, 0, h => (Nat.ne_of_beq_eq_false rfl h).elim
  | 0, 1, h => (Nat.ne_of_beq_eq_false rfl h).elim
  | 0, 2, h => (Nat.ne_of_beq_eq_false rfl h).elim
  | 0, 3, h => (Nat.ne_of_beq_eq_false rfl h).elim
  | 0, 4, _ => Or.inr ⟨rfl, rfl⟩
  | 0, b + 5, h => (big _ _ (Or.inr (ge5 b)) h).elim
  | 1, 0, h => (Nat.ne_of_beq_eq_false rfl h).elim
  | 1, 1, h => (Nat.ne_of_beq_eq_false rfl h).elim
  | 1, 2, h => (Nat.ne_of_beq_eq_false rfl h).elim
  | 1, 3, h => (Nat.ne_of_beq_eq_false rfl h).elim
  | 1, 4, h => (Nat.ne_of_beq_eq_false rfl h).elim
  | 1, b + 5, h => (big _ _ (Or.inr (ge5 b)) h).elim
  | 2, 0, h => (Nat.ne_of_beq_eq_false rfl h).elim
  | 2, 1, h => (Nat.ne_of_beq_eq_false rfl h).elim
  | 2, 2, h => (Nat.ne_of_beq_eq_false rfl h).elim
  | 2, 3, h => (Nat.ne_of_beq_eq_false rfl h).elim
  | 2, 4, h => (Nat.ne_of_beq_eq_false rfl h).elim
  | 2, b + 5, h => (big _ _ (Or.inr (ge5 b)) h).elim
  | 3, 0, h => (Nat.ne_of_beq_eq_false rfl h).elim
  | 3, 1, h => (Nat.ne_of_beq_eq_false rfl h).elim
  | 3, 2, h => (Nat.ne_of_beq_eq_false rfl h).elim
  | 3, 3, h => (Nat.ne_of_beq_eq_false rfl h).elim
  | 3, 4, h => (Nat.ne_of_beq_eq_false rfl h).elim
  | 3, b + 5, h => (big _ _ (Or.inr (ge5 b)) h).elim
  | 4, 0, _ => Or.inl ⟨rfl, rfl⟩
  | 4, 1, h => (Nat.ne_of_beq_eq_false rfl h).elim
  | 4, 2, h => (Nat.ne_of_beq_eq_false rfl h).elim
  | 4, 3, h => (Nat.ne_of_beq_eq_false rfl h).elim
  | 4, 4, h => (Nat.ne_of_beq_eq_false rfl h).elim
  | 4, b + 5, h => (big _ _ (Or.inr (ge5 b)) h).elim
  | a + 5, _, h => (big _ _ (Or.inl (ge5 a)) h).elim

theorem abs_sq (s : Int) : ∃ a : Nat, s * s = Int.ofNat (a * a) ∧ (s = Int.ofNat a ∨ s = -Int.ofNat a) := by
  cases s with
  | ofNat a => exact ⟨a, rfl, Or.inl rfl⟩
  | negSucc a => exact ⟨a + 1, rfl, Or.inr rfl⟩

/-- **s^2 + t^2 = 16 over the integers.** -/
theorem sq16 (s t : Int) (h : s * s + t * t = 16) :
    (t = 0 ∧ (s = 4 ∨ s = -4)) ∨ (s = 0 ∧ (t = 4 ∨ t = -4)) := by
  obtain ⟨a, ea, ha⟩ := abs_sq s
  obtain ⟨b, eb, hb⟩ := abs_sq t
  rw [ea, eb] at h
  have hn : a * a + b * b = 16 := Int.ofNat.inj h
  cases nat16 a b hn with
  | inl hh =>
    rw [hh.1] at hb
    rw [hh.2] at ha
    exact Or.inl ⟨hb.elim (fun e => e) (fun e => e), ha⟩
  | inr hh =>
    rw [hh.1] at ha
    rw [hh.2] at hb
    exact Or.inr ⟨ha.elim (fun e => e) (fun e => e), hb⟩

theorem fin (n : Nat) (A X : Int) (h : Int.ofNat (n + 1) * (4 * (A - X)) = 0) : A = X := by
  have h4 : Int.ofNat (3 + 1) * (A - X) = 0 := mul_cancel n _ h
  have h0 := mul_cancel 3 _ h4
  have e : A = (A - X) + X := by lib_int
  rw [e, h0]
  lib_int

/-- **A is one of c, -c, d, -d.** -/
theorem pin (n : Nat) (A B c d s t : Int)
    (h1 : A * A + B * B = 4 * Int.ofNat (n + 1)) (h2 : c * c + d * d = 4 * Int.ofNat (n + 1))
    (hu : A * c + B * d = Int.ofNat (n + 1) * s) (hv : A * d - B * c = Int.ofNat (n + 1) * t) :
    A = c ∨ A = -c ∨ A = d ∨ A = -d := by
  have e0 : Int.ofNat (n + 1) * (Int.ofNat (n + 1) * (s * s + t * t - 16)) = 0 := by
    have e : Int.ofNat (n + 1) * (Int.ofNat (n + 1) * (s * s + t * t - 16))
        = (Int.ofNat (n + 1) * s) * (Int.ofNat (n + 1) * s) + (Int.ofNat (n + 1) * t) * (Int.ofNat (n + 1) * t)
          - (4 * Int.ofNat (n + 1)) * (4 * Int.ofNat (n + 1)) := by
      generalize Int.ofNat (n + 1) = P
      lib_int
    rw [e, ← hu, ← hv]
    have e2 : (A * c + B * d) * (A * c + B * d) + (A * d - B * c) * (A * d - B * c)
        = (A * A + B * B) * (c * c + d * d) := by lib_int
    rw [e2, h1, h2]
    generalize 4 * Int.ofNat (n + 1) = Q
    lib_int
  have e1 := mul_cancel n _ (mul_cancel n _ e0)
  have hst : s * s + t * t = 16 := by
    have e : s * s + t * t = (s * s + t * t - 16) + 16 := by lib_int
    rw [e, e1]
    rfl
  have key : (4 * Int.ofNat (n + 1)) * A = c * (Int.ofNat (n + 1) * s) + d * (Int.ofNat (n + 1) * t) := by
    rw [← hu, ← hv, ← h2]
    lib_int
  cases sq16 s t hst with
  | inl hh =>
    have ht := hh.1
    cases hh.2 with
    | inl hs =>
      rw [hs, ht] at key
      refine Or.inl (fin n A c ?_)
      have e : (Int.ofNat (n + 1)) * (4 * (A - c)) = (4 * (Int.ofNat (n + 1))) * A - (c * ((Int.ofNat (n + 1)) * 4) + d * ((Int.ofNat (n + 1)) * 0)) := by
        generalize (Int.ofNat (n + 1)) = P
        lib_int
      rw [e, key]
      generalize c * ((Int.ofNat (n + 1)) * 4) + d * ((Int.ofNat (n + 1)) * 0) = w
      lib_int
    | inr hs =>
      rw [hs, ht] at key
      refine Or.inr (Or.inl (fin n A (-c) ?_))
      have e : (Int.ofNat (n + 1)) * (4 * (A - -c)) = (4 * (Int.ofNat (n + 1))) * A - (c * ((Int.ofNat (n + 1)) * -4) + d * ((Int.ofNat (n + 1)) * 0)) := by
        generalize (Int.ofNat (n + 1)) = P
        lib_int
      rw [e, key]
      generalize c * ((Int.ofNat (n + 1)) * -4) + d * ((Int.ofNat (n + 1)) * 0) = w
      lib_int
  | inr hh =>
    have hs := hh.1
    cases hh.2 with
    | inl ht =>
      rw [hs, ht] at key
      refine Or.inr (Or.inr (Or.inl (fin n A d ?_)))
      have e : (Int.ofNat (n + 1)) * (4 * (A - d)) = (4 * (Int.ofNat (n + 1))) * A - (c * ((Int.ofNat (n + 1)) * 0) + d * ((Int.ofNat (n + 1)) * 4)) := by
        generalize (Int.ofNat (n + 1)) = P
        lib_int
      rw [e, key]
      generalize c * ((Int.ofNat (n + 1)) * 0) + d * ((Int.ofNat (n + 1)) * 4) = w
      lib_int
    | inr ht =>
      rw [hs, ht] at key
      refine Or.inr (Or.inr (Or.inr (fin n A (-d) ?_)))
      have e : (Int.ofNat (n + 1)) * (4 * (A - -d)) = (4 * (Int.ofNat (n + 1))) * A - (c * ((Int.ofNat (n + 1)) * 0) + d * ((Int.ofNat (n + 1)) * -4)) := by
        generalize (Int.ofNat (n + 1)) = P
        lib_int
      rw [e, key]
      generalize c * ((Int.ofNat (n + 1)) * 0) + d * ((Int.ofNat (n + 1)) * -4) = w
      lib_int

end TwoSqInt

#print axioms TwoSqInt.zero_of_nn
#print axioms TwoSqInt.nn_cancel
#print axioms TwoSqInt.mul_cancel
#print axioms TwoSqInt.ge5
#print axioms TwoSqInt.big
#print axioms TwoSqInt.nat16
#print axioms TwoSqInt.abs_sq
#print axioms TwoSqInt.sq16
#print axioms TwoSqInt.fin
#print axioms TwoSqInt.pin
