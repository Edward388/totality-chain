/-
  bsd/IntDvdDec.lean — T39 goal BB-1q-4c-1 (toward the irreducible divisor of a Gaussian integer): divisibility of an
  integer by a positive natural number is decided, without the core `%` lemmas: by bsd/IntDivMod.int_divmod,
  X = p q + r with r < p; r = 0 gives p | X, and r = k + 1 excludes it (p m = k + 1 with 0 < k + 1 < p is impossible).
    no_mul_small   p m = k + 1 with k + 1 < p is impossible
    dvd_dec        (exists q, X = p q) or not
  Lean 4 core plus bsd/IntDivMod. Proofs by hand.
-/
import bsd.IntDivMod

namespace IntDvdDec
open LibInt

/-- **p m = k + 1 with k + 1 < p is impossible.** -/
theorem no_mul_small (p k : Nat) (hk : k + 1 < p) : ∀ m : Int, Int.ofNat p * m ≠ Int.ofNat (k + 1)
  | Int.ofNat j, h => by
    have e : p * j = k + 1 := Int.ofNat.inj h
    cases j with
    | zero => exact Nat.noConfusion e
    | succ j' =>
      have e2 : p * (j' + 1) = p * j' + p := rfl
      have hle : p ≤ p * j' + p := LibMod.le_add_l p (p * j')
      rw [← e2, e] at hle
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hk hle)
  | Int.negSucc j, h => by
    have e : Int.negOfNat (p * Nat.succ j) = Int.ofNat (k + 1) := h
    revert e
    generalize p * Nat.succ j = t
    intro e
    cases t with
    | zero => exact Nat.noConfusion (Int.ofNat.inj e)
    | succ t' => exact Int.noConfusion e

/-- **Divisibility of an integer by a positive natural number is decided.** -/
theorem dvd_dec (p : Nat) (hp : 0 < p) (X : Int) :
    (∃ q, X = Int.ofNat p * q) ∨ ¬ ∃ q, X = Int.ofNat p * q := by
  obtain ⟨q, r, hr, hX⟩ := IntDivMod.int_divmod p hp X
  cases r with
  | zero =>
    refine Or.inl ⟨q, ?_⟩
    rw [hX]
    show Int.ofNat p * q + 0 = Int.ofNat p * q
    lib_int
  | succ k =>
    refine Or.inr ?_
    intro ⟨q', h'⟩
    apply no_mul_small p k hr (q' + -q)
    have e0 : Int.ofNat p * q' = Int.ofNat p * q + Int.ofNat (k + 1) := h'.symm.trans hX
    revert e0
    generalize Int.ofNat (k + 1) = R
    generalize Int.ofNat p = P
    intro e0
    calc P * (q' + -q) = P * q' + -(P * q) := by lib_int
      _ = (P * q + R) + -(P * q) := by rw [e0]
      _ = R := by lib_int

end IntDvdDec

#print axioms IntDvdDec.no_mul_small
#print axioms IntDvdDec.dvd_dec
