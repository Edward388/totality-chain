/-
  lib/ISqrt.lean — T46 shared library, cycle 98: integer square root (binary search, with proof of specification).

    bs n f lo hi       binary search preserving lo² ≤ n < hi² (fuel f; the midpoint m = (lo + hi)/2 uses fast core division checked by Bool — no division lemmas needed in proofs)
    isqrt n            ⌊√n⌋  (computable: isqrt 1000000 = 1000 by decide/rfl)
    isqrt_spec         r = isqrt n ⇒ r² ≤ n < (r + 1)²
    isqrt_unique       isqrt n is the only r with r² ≤ n < (r+1)²
  (totality2 bsd/Tunnell.isqrt is a linear search without a specification; k = ⌊√p⌋ of agent3 LANGLANDS Thue lemma, and agent2 NS "needs square roots"
   (integer side).)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ModN
import lib.NatLe

namespace LibISqrt
open LibMod

/-- Midpoint: computed with fast core division, lo < m < hi checked by Bool (otherwise lo + 1). The proofs use no division lemmas. -/
def mid (lo hi : Nat) : Nat :=
  cond (Nat.ble (lo + 1) ((lo + hi) / 2)) (cond (Nat.ble ((lo + hi) / 2 + 1) hi) ((lo + hi) / 2) (lo + 1)) (lo + 1)

def bs (n : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    cond (Nat.beq (lo + 1) hi) lo
      (cond (Nat.ble (mid lo hi * mid lo hi) n) (bs n f (mid lo hi) hi) (bs n f lo (mid lo hi)))

def isqrt (n : Nat) : Nat := bs n n 0 (n + 1)

theorem ble_false {a b : Nat} (h : Nat.ble a b = false) : b < a := by
  cases Nat.lt_or_ge b a with
  | inl hl => exact hl
  | inr hg => rw [Nat.ble_eq_true_of_le hg] at h; exact Bool.noConfusion h

/-- Midpoint: lo + 2 ≤ hi ⇒ lo < m < hi. -/
theorem mid_bounds {lo hi : Nat} (h : lo + 2 ≤ hi) : lo < mid lo hi ∧ mid lo hi < hi := by
  unfold mid
  generalize (lo + hi) / 2 = m
  cases h1 : Nat.ble (lo + 1) m with
  | false => exact ⟨Nat.lt_succ_self lo, h⟩
  | true =>
    cases h2 : Nat.ble (m + 1) hi with
    | false => exact ⟨Nat.lt_succ_self lo, h⟩
    | true => exact ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2⟩

/-- **Invariant and specification.** -/
theorem bs_spec (n : Nat) : ∀ f lo hi, lo * lo ≤ n → n < hi * hi → lo < hi → hi ≤ lo + f + 1 →
    bs n f lo hi * bs n f lo hi ≤ n ∧ n < (bs n f lo hi + 1) * (bs n f lo hi + 1)
  | 0, lo, hi, h1, h2, h3, h4 => by
    have : hi = lo + 1 := Nat.le_antisymm h4 h3
    subst this; exact ⟨h1, h2⟩
  | f + 1, lo, hi, h1, h2, h3, h4 => by
    show cond (Nat.beq (lo + 1) hi) lo _ * cond (Nat.beq (lo + 1) hi) lo _ ≤ n ∧
      n < (cond (Nat.beq (lo + 1) hi) lo _ + 1) * (cond (Nat.beq (lo + 1) hi) lo _ + 1)
    cases hb : Nat.beq (lo + 1) hi with
    | true =>
      have e : lo + 1 = hi := LibMod.beq_true hb
      subst e; exact ⟨h1, h2⟩
    | false =>
      have hne : lo + 1 ≠ hi := fun e => by rw [e, LibMod.beq_self] at hb; exact Bool.noConfusion hb
      have h2' : lo + 2 ≤ hi := by
        cases Nat.lt_or_eq_of_le h3 with
        | inl hl => exact hl
        | inr he => exact absurd he hne
      have ⟨m1, m2⟩ := mid_bounds h2'
      generalize mid lo hi = m at m1 m2
      show cond (Nat.ble (m * m) n) (bs n f m hi) (bs n f lo m) * cond (Nat.ble (m * m) n) (bs n f m hi) (bs n f lo m) ≤ n ∧
        n < (cond (Nat.ble (m * m) n) (bs n f m hi) (bs n f lo m) + 1) * (cond (Nat.ble (m * m) n) (bs n f m hi) (bs n f lo m) + 1)
      cases hm : Nat.ble (m * m) n with
      | true =>
        apply bs_spec n f m hi (Nat.le_of_ble_eq_true hm) h2 m2
        -- hi ≤ lo + f + 2 ≤ m + f + 1
        exact Nat.le_trans h4 (by
          show lo + (f + 1) + 1 ≤ m + f + 1
          rw [show lo + (f + 1) + 1 = (lo + 1) + f + 1 by lib_nat]
          exact Nat.add_le_add_right (Nat.add_le_add_right m1 f) 1)
      | false =>
        apply bs_spec n f lo m h1 (ble_false hm) m1
        exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le m2 (by
          show hi ≤ lo + f + 1 + 1
          rw [show lo + f + 1 + 1 = lo + (f + 1) + 1 by lib_nat]; exact h4))

/-- **Specification of ⌊√n⌋.** -/
theorem isqrt_spec (n : Nat) : isqrt n * isqrt n ≤ n ∧ n < (isqrt n + 1) * (isqrt n + 1) :=
  bs_spec n n 0 (n + 1) (Nat.zero_le n)
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (by lib_nat_le))
    (Nat.succ_le_succ (Nat.zero_le n)) (by rw [show 0 + n + 1 = n + 1 by lib_nat]; exact Nat.le_refl _)

theorem sq_lt_sq {a b : Nat} (h : a * a < b * b) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl hl => exact hl
  | inr hg => exact absurd h (Nat.not_lt_of_le (Nat.mul_le_mul hg hg))

/-- **Uniqueness.** -/
theorem isqrt_unique {n r : Nat} (h1 : r * r ≤ n) (h2 : n < (r + 1) * (r + 1)) : isqrt n = r := by
  have ⟨s1, s2⟩ := isqrt_spec n
  have a : isqrt n < r + 1 := sq_lt_sq (Nat.lt_of_le_of_lt s1 h2)
  have b : r < isqrt n + 1 := sq_lt_sq (Nat.lt_of_le_of_lt h1 s2)
  exact Nat.le_antisymm (Nat.le_of_lt_succ a) (Nat.le_of_lt_succ b)

example : isqrt 1000000 = 1000 := by decide
example : isqrt 99 = 9 := by decide

end LibISqrt

#print axioms LibISqrt.mid_bounds
#print axioms LibISqrt.bs_spec
#print axioms LibISqrt.isqrt_spec
#print axioms LibISqrt.isqrt_unique

#print axioms LibISqrt.ble_false
#print axioms LibISqrt.sq_lt_sq
