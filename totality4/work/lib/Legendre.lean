/-
  lib/Legendre.lean — T46 shared library, cycle 29: integer-valued Legendre symbol.

  BSD_LOG: character sums "need signed sums". p = 2m + 3 prime, 𝔽_p = LibMod.znR (k m):
    leg a : Int            0 (a = 0), 1 (a^((p−1)/2) = 1), −1 (otherwise)
    leg_euler              castZ (leg a) = a^((p−1)/2)   (in 𝔽_p, Euler)
    leg_mul                leg (a b) = leg a · leg b
    leg_sq                 b ≠ 0 ⇒ leg (b²) = 1
    leg_one_iff            a ≠ 0 ⇒ (leg a = 1 ↔ a is a square)
    leg_cases              leg a ∈ {−1, 0, 1}
  Sums can be used directly over LibSum.sum LibInt... (the integer ring intR).

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EulerCrit
import lib.IntRing

namespace LibLeg
open DetChain LibRing LibMod LibZp LibEulerCrit

theorem ite_t {α : Type} {c : Prop} [inst : Decidable c] (h : c) (a b : α) : @ite α c inst a b = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

theorem ite_f {α : Type} {c : Prop} [inst : Decidable c] (h : ¬ c) (a b : α) : @ite α c inst a b = b := by
  cases inst with
  | isTrue hc => exact absurd hc h
  | isFalse _ => rfl

variable (m : Nat)

/-- Legendre symbol. -/
def leg (a : ZN (k m)) : Int :=
  if a = (znR (k m)).zero then 0
  else if pw (znR (k m)) a (m + 1) = (znR (k m)).one then 1 else -1

theorem leg_cases (a : ZN (k m)) : leg m a = 0 ∨ leg m a = 1 ∨ leg m a = -1 := by
  unfold leg
  by_cases h0 : a = (znR (k m)).zero
  · rw [ite_t h0]; exact Or.inl rfl
  · rw [ite_f h0]
    by_cases h1 : pw (znR (k m)) a (m + 1) = (znR (k m)).one
    · rw [ite_t h1]; exact Or.inr (Or.inl rfl)
    · rw [ite_f h1]; exact Or.inr (Or.inr rfl)

variable (hp : Prime1 (k m))
include hp

/-- **Euler.** castZ (leg a) = a^((p−1)/2). -/
theorem leg_euler (a : ZN (k m)) : castZ (znR (k m)) (leg m a) = pw (znR (k m)) a (m + 1) := by
  unfold leg
  by_cases h0 : a = (znR (k m)).zero
  · rw [ite_t h0, h0]
    show (znR (k m)).zero = (znR (k m)).mul (pw (znR (k m)) (znR (k m)).zero m) (znR (k m)).zero
    exact (mul_zero (znR (k m)) _).symm
  · rw [ite_f h0]
    by_cases h1 : pw (znR (k m)) a (m + 1) = (znR (k m)).one
    · rw [ite_t h1, h1]
      show (znR (k m)).add (znR (k m)).one (znR (k m)).zero = (znR (k m)).one
      exact add_zero' (znR (k m)) _
    · rw [ite_f h1]
      cases LibEuler.euler_pm (m + 1) hp a h0 with
      | inl h => exact absurd h h1
      | inr h =>
        rw [h]
        show (znR (k m)).neg (castN (znR (k m)) 1) = (znR (k m)).neg (znR (k m)).one
        show (znR (k m)).neg ((znR (k m)).add (znR (k m)).one (znR (k m)).zero) = (znR (k m)).neg (znR (k m)).one
        rw [add_zero']

omit hp in
theorem leg_zero : leg m (znR (k m)).zero = 0 := ite_t rfl _ _

omit hp in
theorem leg_one {a : ZN (k m)} (h0 : a ≠ (znR (k m)).zero) (h1 : pw (znR (k m)) a (m + 1) = (znR (k m)).one) :
    leg m a = 1 := by
  unfold leg; rw [ite_f h0, ite_t h1]

omit hp in
/-- −1 ≠ 1 in 𝔽_p (p ≥ 3). -/
theorem neg_one_ne : (znR (k m)).neg (znR (k m)).one ≠ (znR (k m)).one := by
  intro e
  have hv := congrArg Subtype.val e
  have e1 : md (k m + 1) (k m * md (k m + 1) 1) = md (k m + 1) 1 := hv
  rw [md_mul_r (pos (k m)), show k m * 1 = k m by lib_nat, md_of_lt (pos (k m)) (Nat.lt_succ_self _),
    md_of_lt (pos (k m)) (one_lt m)] at e1
  have : 2 < k m + 1 := two_lt m
  rw [e1] at this
  exact absurd this (by decide)

omit hp in
theorem leg_neg {a : ZN (k m)} (h0 : a ≠ (znR (k m)).zero)
    (h1 : pw (znR (k m)) a (m + 1) = (znR (k m)).neg (znR (k m)).one) : leg m a = -1 := by
  unfold leg; rw [ite_f h0, ite_f (fun h => neg_one_ne m (h1.symm.trans h))]

/-- **Multiplicativity.** -/
theorem leg_mul (a b : ZN (k m)) : leg m ((znR (k m)).mul a b) = leg m a * leg m b := by
  let F := znR (k m)
  by_cases ha : a = F.zero
  · have : F.mul a b = F.zero := by rw [ha]; exact zero_mul' F b
    rw [this, ha, leg_zero]
    rcases leg_cases m b with h | h | h <;> rw [h] <;> rfl
  by_cases hb : b = F.zero
  · have : F.mul a b = F.zero := by rw [hb]; exact mul_zero F a
    rw [this, hb, leg_zero]
    rcases leg_cases m a with h | h | h <;> rw [h] <;> rfl
  have hab : F.mul a b ≠ F.zero := by
    intro e
    cases zp_noZD (k m) hp a b e with
    | inl h => exact ha h
    | inr h => exact hb h
  have hmul : pw F (F.mul a b) (m + 1) = F.mul (pw F a (m + 1)) (pw F b (m + 1)) := LibEuler.mul_pw_r F a b (m + 1)
  cases LibEuler.euler_pm (m + 1) hp a ha with
  | inl a1 => cases LibEuler.euler_pm (m + 1) hp b hb with
    | inl b1 =>
      rw [leg_one m ha a1, leg_one m hb b1, leg_one m hab (by rw [hmul, a1, b1]; lib_ring)]; rfl
    | inr b1 =>
      rw [leg_one m ha a1, leg_neg m hb b1, leg_neg m hab (by rw [hmul, a1, b1]; lib_ring)]; rfl
  | inr a1 => cases LibEuler.euler_pm (m + 1) hp b hb with
    | inl b1 =>
      rw [leg_neg m ha a1, leg_one m hb b1, leg_neg m hab (by rw [hmul, a1, b1]; lib_ring)]; rfl
    | inr b1 =>
      rw [leg_neg m ha a1, leg_neg m hb b1, leg_one m hab (by rw [hmul, a1, b1]; lib_ring)]; rfl

/-- The symbol of a square is 1. -/
theorem leg_sq (b : ZN (k m)) (hb : b ≠ (znR (k m)).zero) : leg m ((znR (k m)).mul b b) = 1 := by
  rw [leg_mul m hp]
  rcases leg_cases m b with h | h | h
  · exact absurd (by unfold leg at h; by_cases h0 : b = (znR (k m)).zero
                     · exact h0
                     · rw [ite_f h0] at h; by_cases h1 : pw (znR (k m)) b (m + 1) = (znR (k m)).one
                       · rw [ite_t h1] at h; exact absurd h (by decide)
                       · rw [ite_f h1] at h; exact absurd h (by decide)) hb
  · rw [h]; rfl
  · rw [h]; rfl

/-- a ≠ 0 ⇒ (leg a = 1 ↔ a is a square). -/
theorem leg_one_iff (a : ZN (k m)) (ha : a ≠ (znR (k m)).zero) : leg m a = 1 ↔ ∃ b, (znR (k m)).mul b b = a := by
  constructor
  · intro h
    apply (euler_criterion m hp a ha).1
    unfold leg at h; rw [ite_f ha] at h
    by_cases h1 : pw (znR (k m)) a (m + 1) = (znR (k m)).one
    · exact h1
    · rw [ite_f h1] at h; exact absurd h (by decide)
  · intro hb
    exact leg_one m ha ((euler_criterion m hp a ha).2 hb)

end LibLeg

#print axioms LibLeg.leg_euler
#print axioms LibLeg.leg_mul
#print axioms LibLeg.leg_sq
#print axioms LibLeg.leg_one_iff

#print axioms LibLeg.ite_t
#print axioms LibLeg.ite_f
#print axioms LibLeg.leg_cases
#print axioms LibLeg.leg_zero
#print axioms LibLeg.leg_one
#print axioms LibLeg.neg_one_ne
#print axioms LibLeg.leg_neg
