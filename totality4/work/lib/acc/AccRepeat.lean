/-
  lib/acc/AccRepeat.lean — T46 shared library, P vs NP cell 4 (A3-EW), verifier repetition: running a test k times on
  independent random choices (tuples in polysL l k) accepts exactly when every run accepts, and the number of
  accepting tuples is (number of accepting choices)^k (rep_count). So a test that accepts all S choices accepts all
  S^k tuples, and a test that accepts at most half of the choices accepts at most S^k / 2^k tuples (rep_half:
  2^k · A^k ≤ S^k from 2A ≤ S).
    cnt_consA, cnt_bindA, rep_count, pow_mono, mul_pow, rep_half
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLowParam

namespace LibAccRepeat
open LibAccMajVote LibAccLineFit LibAccMarkov LibAccSZMulti LibAccLineDecode

section
variable {X : Type}

theorem cnt_consA (acc : X → Bool) (a : X) : ∀ ps : List (List X),
    cntB (fun t => allB acc t) (consA a ps) = LibAccSZMulti.ind (acc a) * cntB (fun t => allB acc t) ps
  | [] => (Nat.mul_zero _).symm
  | p :: ps => by
    show LibAccSZMulti.ind (acc a && allB acc p) + cntB (fun t => allB acc t) (consA a ps) =
      LibAccSZMulti.ind (acc a) * (LibAccSZMulti.ind (allB acc p) + cntB (fun t => allB acc t) ps)
    rw [cnt_consA acc a ps, Nat.left_distrib]
    refine congrArg (· + _) ?_
    cases acc a with
    | true => show LibAccSZMulti.ind (allB acc p) = 1 * _; rw [Nat.one_mul]
    | false => show 0 = 0 * _; rw [Nat.zero_mul]

theorem cnt_bindA (acc : X → Bool) (ps : List (List X)) : ∀ els : List X,
    cntB (fun t => allB acc t) (bindA ps els) = cntB acc els * cntB (fun t => allB acc t) ps
  | [] => (Nat.zero_mul _).symm
  | a :: els => by
    show cntB (fun t => allB acc t) (consA a ps ++ bindA ps els) =
      (LibAccSZMulti.ind (acc a) + cntB acc els) * cntB (fun t => allB acc t) ps
    rw [cnt_app, cnt_consA, cnt_bindA acc ps els]
    generalize LibAccSZMulti.ind (acc a) = i; generalize cntB acc els = c; generalize cntB (fun t => allB acc t) ps = q
    lib_nat

/-- **k independent runs accept on (accepting choices)^k tuples.** -/
theorem rep_count (acc : X → Bool) (els : List X) : ∀ k : Nat,
    cntB (fun t => allB acc t) (polysL els k) = cntB acc els ^ k
  | 0 => rfl
  | k + 1 => by
    show cntB (fun t => allB acc t) (bindA (polysL els k) els) = cntB acc els ^ k * cntB acc els
    rw [cnt_bindA, rep_count acc els k, Nat.mul_comm]

end

theorem pow_mono (a b : Nat) (h : a ≤ b) : ∀ k : Nat, a ^ k ≤ b ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => Nat.mul_le_mul (pow_mono a b h k) h

theorem mul_pow (a b : Nat) : ∀ k : Nat, (a * b) ^ k = a ^ k * b ^ k
  | 0 => rfl
  | k + 1 => by
    show (a * b) ^ k * (a * b) = (a ^ k * a) * (b ^ k * b)
    rw [mul_pow a b k]
    generalize a ^ k = x; generalize b ^ k = y
    lib_nat

/-- **Repetition shrinks a half-acceptance to 1/2^k.** -/
theorem rep_half (A S : Nat) (h : 2 * A ≤ S) (k : Nat) : 2 ^ k * A ^ k ≤ S ^ k := by
  rw [← mul_pow]; exact pow_mono _ _ h k

end LibAccRepeat

#print axioms LibAccRepeat.cnt_consA
#print axioms LibAccRepeat.cnt_bindA
#print axioms LibAccRepeat.rep_count
#print axioms LibAccRepeat.pow_mono
#print axioms LibAccRepeat.mul_pow
#print axioms LibAccRepeat.rep_half
