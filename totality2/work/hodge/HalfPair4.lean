/-
  hodge/HalfPair4.lean — T41 (goal G529b-q, piece 5): the half sum of an odd number of signs is nonzero, and with
  HalfPair3.chi_ident the full weighted sum is nonzero, over a commutative ring whose natural numbers are distinct
  (castN injective) and without zero divisors:
    sign_count   f(0) = 0 and f(a) = ±1 for 1 ≤ a ≤ j ⇒ Σ_{a<j+1} f(a) = m − m′ with m + m′ = j,
    half_ne      q odd ⇒ Σ_{a<q+1} f(a) ≠ 0,
    weighted_ne  S·(c̄ − 2) = P·H, P ≠ 0, H ≠ 0 ⇒ S ≠ 0.
  For the quadratic character mod p ≡ 3 (mod 4) (q = (p − 1)/2 odd): Σ_a a·(a/p) ≠ 0, i.e. B_{1,χ} ≠ 0.

  Lean 4 core plus hodge/SignParity, NSChain, lib/RingTac.
-/
import hodge.SignParity
import NSChain
import lib.RingTac

namespace HalfPair4
open DetChain NSChain LibRing

section Gen
variable {R : Type} (K : CRing R)

/-- **Σ_{a<j+1} f(a) = m − m′ with m + m′ = j** -/
theorem sign_count (f : Nat → R) (hf0 : f 0 = K.zero) (q : Nat)
    (hs : ∀ a, 1 ≤ a → a ≤ q → f a = K.one ∨ f a = K.neg K.one) :
    ∀ j, j ≤ q → ∃ m m' : Nat, m + m' = j ∧ sumN K f (j + 1) = K.add (castN K m) (K.neg (castN K m'))
  | 0, _ => ⟨0, 0, rfl, by
      show K.add K.zero (f 0) = K.add K.zero (K.neg K.zero)
      rw [hf0]; lib_ring⟩
  | j + 1, hj => by
    have ⟨m, m', hmm, hS⟩ := sign_count f hf0 q hs j (Nat.le_of_succ_le hj)
    have hS' : sumN K f (j + 1 + 1) = K.add (sumN K f (j + 1)) (f (j + 1)) := rfl
    cases hs (j + 1) (Nat.succ_le_succ (Nat.zero_le j)) hj with
    | inl h =>
      refine ⟨m + 1, m', ?_, ?_⟩
      · rw [Nat.add_right_comm, hmm]
      · rw [hS', hS, h]
        show K.add (K.add (castN K m) (K.neg (castN K m'))) K.one
          = K.add (K.add K.one (castN K m)) (K.neg (castN K m'))
        lib_ring
    | inr h =>
      refine ⟨m, m' + 1, ?_, ?_⟩
      · show m + m' + 1 = j + 1
        rw [hmm]
      · rw [hS', hS, h]
        show K.add (K.add (castN K m) (K.neg (castN K m'))) (K.neg K.one)
          = K.add (castN K m) (K.neg (K.add K.one (castN K m')))
        lib_ring

/-- x − y = 0 ⇒ x = y -/
theorem eq_of_sub (x y : R) (h : K.add x (K.neg y) = K.zero) : x = y := by
  calc x = K.add (K.add x (K.neg y)) y := by lib_ring
    _ = K.add K.zero y := by rw [h]
    _ = y := by lib_ring

/-- **an odd number of signs does not sum to zero** -/
theorem half_ne (f : Nat → R) (hf0 : f 0 = K.zero) (k : Nat)
    (hs : ∀ a, 1 ≤ a → a ≤ 2 * k + 1 → f a = K.one ∨ f a = K.neg K.one)
    (hinj : ∀ a b : Nat, castN K a = castN K b → a = b) : sumN K f (2 * k + 1 + 1) ≠ K.zero := by
  intro h0
  have ⟨m, m', hmm, hS⟩ := sign_count K f hf0 (2 * k + 1) hs (2 * k + 1) (Nat.le_refl _)
  rw [hS] at h0
  have e := hinj m m' (eq_of_sub K _ _ h0)
  rw [e, SignParity.two_mul'] at hmm
  exact TorsionImage.odd_ne_even k m' hmm.symm

/-- **S(c̄ − 2) = PH, P ≠ 0, H ≠ 0 ⇒ S ≠ 0** -/
theorem weighted_ne (S P H d : R) (hid : K.mul S d = K.mul P H)
    (hdom : ∀ x y : R, K.mul x y = K.zero → x = K.zero ∨ y = K.zero) (hP : P ≠ K.zero) (hH : H ≠ K.zero) :
    S ≠ K.zero := by
  intro hS
  have z : K.mul P H = K.zero := by
    rw [← hid, hS]; lib_ring
  cases hdom P H z with
  | inl h => exact hP h
  | inr h => exact hH h

end Gen

end HalfPair4

#print axioms HalfPair4.sign_count
#print axioms HalfPair4.eq_of_sub
#print axioms HalfPair4.half_ne
#print axioms HalfPair4.weighted_ne
