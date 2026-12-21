/-
  lib/acc/AccRepeatBern.lean — T46 shared library, P vs NP cell 4 (A3-EW), verifier repetition (amount): a test that
  rejects F of the S choices, run k times with k F ≥ S, accepts at most half of the tuples. In integers, with
  a + F = S (a accepting choices): S (S + F)^k ≥ S^k (S + k F) (Bernoulli, bern), a (S + F) ≤ S^2 (sq_le), so
  2 a^k ≤ S^k (rep_bern). With rep_count: 2 · #{accepting k-tuples} ≤ S^k (rep_half_count).
    bern, sq_le, pow_mul2, rep_bern, rep_half_count
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccRepeat

namespace LibAccRepeatBern
open LibAccMajVote LibAccLineFit LibAccMarkov LibAccSZMulti LibAccLineDecode LibAccRepeat

/-- Bernoulli's inequality, multiplied out. -/
theorem bern (S F : Nat) : ∀ k : Nat, S ^ k * (S + k * F) ≤ S * (S + F) ^ k
  | 0 => by show 1 * (S + 0 * F) ≤ S * 1; rw [Nat.zero_mul, Nat.one_mul, Nat.mul_one, Nat.add_zero]; exact Nat.le_refl _
  | k + 1 => by
    have ih := bern S F k
    show S ^ k * S * (S + (k + 1) * F) ≤ S * ((S + F) ^ k * (S + F))
    have h1 : S ^ k * S * (S + (k + 1) * F) ≤ S ^ k * (S + k * F) * (S + F) := by
      have q : S ^ k * (S + k * F) * (S + F) = S ^ k * S * (S + (k + 1) * F) + S ^ k * (k * F * F) := by
        generalize S ^ k = p; lib_nat
      rw [q]; exact Nat.le_add_right _ _
    have h2 : S ^ k * (S + k * F) * (S + F) ≤ S * (S + F) ^ k * (S + F) := Nat.mul_le_mul_right _ ih
    have q2 : S * (S + F) ^ k * (S + F) = S * ((S + F) ^ k * (S + F)) := by
      generalize (S + F) ^ k = p; lib_nat
    exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_of_eq q2))

theorem sq_le (a F : Nat) : a * ((a + F) + F) ≤ (a + F) * (a + F) := by
  have q : (a + F) * (a + F) = a * ((a + F) + F) + F * F := by lib_nat
  rw [q]; exact Nat.le_add_right _ _

theorem pow_mul2 (x y : Nat) (k : Nat) : x ^ k * y ^ k = (x * y) ^ k := (mul_pow x y k).symm

/-- **k runs with k F ≥ S accept at most half.** -/
theorem rep_bern (a F S k : Nat) (ha : a + F = S) (hk : S ≤ k * F) (hS : 1 ≤ S) : 2 * a ^ k ≤ S ^ k := by
  have b := bern S F k
  have b2 : S ^ k * (2 * S) ≤ S * (S + F) ^ k := by
    refine Nat.le_trans (Nat.mul_le_mul_left _ ?_) b
    have q : 2 * S = S + S := by lib_nat
    rw [q]; exact Nat.add_le_add_left hk S
  have p1 : a ^ k * (S + F) ^ k ≤ (S * S) ^ k := by
    rw [pow_mul2]; refine pow_mono _ _ ?_ k
    rw [← ha]; exact sq_le a F
  have c1 : a ^ k * (S ^ k * (2 * S)) ≤ a ^ k * (S * (S + F) ^ k) := Nat.mul_le_mul_left _ b2
  have c2 : a ^ k * (S * (S + F) ^ k) = S * (a ^ k * (S + F) ^ k) := by
    generalize a ^ k = x; generalize (S + F) ^ k = y; lib_nat
  have c3 : S * (a ^ k * (S + F) ^ k) ≤ S * ((S * S) ^ k) := Nat.mul_le_mul_left _ p1
  have c4 : (S * S) ^ k = S ^ k * S ^ k := (mul_pow S S k)
  rw [c4] at c3
  have hSk : 1 ≤ S ^ k * S := Nat.le_trans (by decide : 1 ≤ 1 * 1)
    (Nat.mul_le_mul (LibAccLowParam.pow_pos1 S hS k) hS)
  refine LibAccLowClose.mul_cancel (S ^ k * S) _ _ hSk ?_
  have e1 : S ^ k * S * (2 * a ^ k) = a ^ k * (S ^ k * (2 * S)) := by
    generalize a ^ k = x; generalize S ^ k = y; lib_nat
  have e2 : S ^ k * S * S ^ k = S * (S ^ k * S ^ k) := by
    generalize S ^ k = y; lib_nat
  rw [e1, e2]
  exact Nat.le_trans c1 (Nat.le_trans (Nat.le_of_eq c2) c3)

/-- **Accepting k-tuples are at most half.** -/
theorem rep_half_count {X : Type} (acc : X → Bool) (els : List X) (F k : Nat)
    (ha : cntB acc els + F = els.length) (hk : els.length ≤ k * F) (hS : 1 ≤ els.length) :
    2 * cntB (fun t => allB acc t) (polysL els k) ≤ els.length ^ k := by
  rw [rep_count]
  exact rep_bern _ F _ k ha hk hS

end LibAccRepeatBern

#print axioms LibAccRepeatBern.bern
#print axioms LibAccRepeatBern.sq_le
#print axioms LibAccRepeatBern.pow_mul2
#print axioms LibAccRepeatBern.rep_bern
#print axioms LibAccRepeatBern.rep_half_count
