/-
  lib/NoZDBasics.lean — T46 shared library, cycle 301: basic facts about commutative rings without zero divisors.

    sq_zero        a² = 0 ⇒ a = 0
    mul_cancel     a ≠ 0, a b = a c ⇒ b = c
    sq_eq_sq       a² = b² ⇒ a = b ∨ a = −b
    sq_one         x² = 1 ⇒ x = 1 ∨ x = −1
    mul_ne         a, b ≠ 0 ⇒ a b ≠ 0
  (general version of agent1 lang/Inf5mod24.sq_zero, HasseDavenport.sq_zero, agent2 bsd/SqCount.sq_zero.)
  Lean 4 core only, no axioms.
-/
import lib.RingTac

namespace LibNoZD
open DetChain LibRing

variable {R : Type} (K : CRing R) (hK : NoZD K)

include hK in
theorem sq_zero (a : R) (h : K.mul a a = K.zero) : a = K.zero := by
  cases hK a a h with
  | inl e => exact e
  | inr e => exact e

include hK in
theorem mul_cancel (a b c : R) (ha : a ≠ K.zero) (h : K.mul a b = K.mul a c) : b = c := by
  have e : K.mul a (K.add b (K.neg c)) = K.zero := by
    have : K.mul a (K.add b (K.neg c)) = K.add (K.mul a b) (K.neg (K.mul a c)) := by lib_ring
    rw [this, h]; lib_ring
  cases hK _ _ e with
  | inl e1 => exact absurd e1 ha
  | inr e2 =>
    have : b = K.add (K.add b (K.neg c)) c := by lib_ring
    rw [this, e2]; lib_ring

include hK in
theorem sq_eq_sq (a b : R) (h : K.mul a a = K.mul b b) : a = b ∨ a = K.neg b := by
  have e : K.mul (K.add a (K.neg b)) (K.add a b) = K.zero := by
    have : K.mul (K.add a (K.neg b)) (K.add a b) = K.add (K.mul a a) (K.neg (K.mul b b)) := by lib_ring
    rw [this, h]; lib_ring
  cases hK _ _ e with
  | inl e1 =>
    left
    have : a = K.add (K.add a (K.neg b)) b := by lib_ring
    rw [this, e1]; lib_ring
  | inr e2 =>
    right
    have : a = K.add (K.add a b) (K.neg b) := by lib_ring
    rw [this, e2]; lib_ring

include hK in
theorem sq_one (x : R) (h : K.mul x x = K.one) : x = K.one ∨ x = K.neg K.one :=
  sq_eq_sq K hK x K.one (by rw [h]; lib_ring)

include hK in
theorem mul_ne {a b : R} (ha : a ≠ K.zero) (hb : b ≠ K.zero) : K.mul a b ≠ K.zero := fun e => by
  cases hK _ _ e with
  | inl h => exact ha h
  | inr h => exact hb h

end LibNoZD

#print axioms LibNoZD.sq_zero
#print axioms LibNoZD.mul_cancel
#print axioms LibNoZD.sq_eq_sq
#print axioms LibNoZD.sq_one
#print axioms LibNoZD.mul_ne
