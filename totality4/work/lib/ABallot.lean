/-
  lib/ABallot.lean — T46 shared library (G2535, for agent3 (SU(2) Haar moments in closed form, every k)):
    cB                    Pascal binomial coefficients (own definition)
    cB_zero_of_lt         n < k ⇒ C(n, k) = 0
    ballot_closed         ballot(m + 2r, m) + C(m + 2r, m + r + 1) = C(m + 2r, r)
                          (reflection principle: ballot = C(n, r) − C(n, r − 1))
    haar_catalan          ballot(2k, 0) + C(2k, k + 1) = C(2k, k)   (the 2k-th SU(2) moment is the Catalan number)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASU2Exp

namespace LibABallot
open LibASU2Mom

def cB : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => cB n k + cB n (k + 1)

theorem cB_zero_of_lt : ∀ n k, n < k → cB n k = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, k + 1, h => by
    show cB n k + cB n (k + 1) = 0
    have h1 : n < k := Nat.lt_of_succ_lt_succ h
    rw [cB_zero_of_lt n k h1, cB_zero_of_lt n (k + 1) (Nat.lt_succ_of_lt h1)]

theorem cB_zero (n : Nat) : cB n 0 = 1 := by
  cases n with
  | zero => rfl
  | succ n => rfl

theorem main : ∀ n m r, m + 2 * r = n → ballot n m + cB n (m + r + 1) = cB n r
  | 0, m, r, h => by
    cases m with
    | succ m =>
      have h' : m + 2 * r + 1 = 0 := by rw [← h]; lib_nat
      exact Nat.noConfusion h'
    | zero =>
      cases r with
      | succ r =>
        have h' : 2 * r + 1 + 1 = 0 := by rw [← h]; lib_nat
        exact Nat.noConfusion h'
      | zero => rfl
  | n + 1, 0, r, h => by
    cases r with
    | zero => exact Nat.noConfusion h
    | succ s =>
      have hn : 1 + 2 * s = n := Nat.succ.inj (show 1 + 2 * s + 1 = n + 1 by rw [← h]; lib_nat)
      have ih := main n 1 s hn
      show ballot n 1 + cB (n + 1) (0 + (s + 1) + 1) = cB (n + 1) (s + 1)
      rw [show 0 + (s + 1) + 1 = (s + 1) + 1 by lib_nat]
      show ballot n 1 + (cB n (s + 1) + cB n (s + 2)) = cB n s + cB n (s + 1)
      rw [show 1 + s + 1 = s + 2 by lib_nat] at ih
      rw [← ih]
      generalize ballot n 1 = A
      generalize cB n (s + 1) = B
      generalize cB n (s + 2) = C
      lib_nat
  | n + 1, m + 1, r, h => by
    show ballot n m + ballot n (m + 2) + cB (n + 1) (m + 1 + r + 1) = cB (n + 1) r
    have hn : m + 2 * r = n := Nat.succ.inj (show m + 2 * r + 1 = n + 1 by rw [← h]; lib_nat)
    have ih1 := main n m r hn
    cases r with
    | zero =>
      have hm : m = n := hn
      rw [hm] at ih1 ⊢
      rw [ballot_zero n (n + 2) (Nat.lt_succ_of_lt (Nat.lt_succ_self n)),
        cB_zero_of_lt (n + 1) (n + 1 + 0 + 1) (Nat.lt_succ_self _), cB_zero]
      rw [cB_zero, cB_zero_of_lt n (n + 0 + 1) (Nat.lt_succ_self _)] at ih1
      exact ih1
    | succ s =>
      have ih2 := main n (m + 2) s (by rw [← hn]; lib_nat)
      show ballot n m + ballot n (m + 2) + (cB n (m + 1 + s + 1) + cB n (m + 1 + s + 1 + 1)) = cB n s + cB n (s + 1)
      rw [show m + (s + 1) + 1 = m + 1 + s + 1 by lib_nat] at ih1
      rw [show m + 2 + s + 1 = m + 1 + s + 1 + 1 by lib_nat] at ih2
      rw [← ih1, ← ih2]
      generalize ballot n m = A
      generalize ballot n (m + 2) = B
      generalize cB n (m + 1 + s + 1) = C
      generalize cB n (m + 1 + s + 1 + 1) = D
      lib_nat

/-- **Ballot numbers by reflection.** -/
theorem ballot_closed (m r : Nat) : ballot (m + 2 * r) m + cB (m + 2 * r) (m + r + 1) = cB (m + 2 * r) r :=
  main (m + 2 * r) m r rfl

/-- **The SU(2) Haar moments are the Catalan numbers.** -/
theorem haar_catalan (k : Nat) : ballot (2 * k) 0 + cB (2 * k) (k + 1) = cB (2 * k) k := by
  have h := ballot_closed 0 k
  rw [show 0 + 2 * k = 2 * k by lib_nat, show 0 + k + 1 = k + 1 by lib_nat] at h
  exact h

end LibABallot

#print axioms LibABallot.cB_zero_of_lt
#print axioms LibABallot.ballot_closed
#print axioms LibABallot.haar_catalan

#print axioms LibABallot.cB_zero
#print axioms LibABallot.main
