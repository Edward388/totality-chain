/-
  ym/ExpGain — T45C, UV2 step (d): scalar inequalities for the truncated exponential ex N x = Σ_{k ≤ N} x^k / k! over the rationals.
    E_ex       E_N(x) = N! ex N x
    ex_mul     ex N x · ex M y ≤ ex (N+M) (x+y) for x, y ≥ 0
    ex_two     2^d ≤ ex d d
    ex_tail    ex (n+J) x ≤ 2 ex n x when 2x ≤ n+1
    ex_gain    **2^d ex (n+d+1) x ≤ ex (n+d+1) (x+d+1) when 2x ≤ n+1**
  Lean 4 core only, no axioms.
-/
import ym.ExpRat
import ym.ExpProdTail
import ym.PolyJensen
import ym.B2Box
import ym.VThetaLo
import ym.UVRec
import ym.R2aAbs
import ym.SU2CharExp
import stmt.clay.HaarPos

namespace ExpGain

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing Open.YangMillsC.AltFact LinkIntegral SU2Char ExpProdE ExpProdTail ExpRat

def ex (N : Nat) (x : Q) : Q := expR ratR cfQ N x

/-- the k-th term -/
def tk (x : Q) (k : Nat) : Q := ratR.mul (cfQ k) (pwR ratR x k)

theorem tk_nn (x : Q) (hx : ratO.le ratR.zero x) (k : Nat) : ratO.le ratR.zero (tk x k) :=
  ratO.mul_nonneg _ _ (cfQ_nn k) (pw_nn ratR ratO x hx one_nn k)

theorem ex_nn (N : Nat) (x : Q) (hx : ratO.le ratR.zero x) : ratO.le ratR.zero (ex N x) := expR_nn ratR ratO cfQ one_nn cfQ_nn N x hx

theorem cf_succ (k : Nat) : ratR.mul (cN ratR (k + 1)) (cfQ (k + 1)) = cfQ k := by
  have hc := LibExpCauchy.cast_succ_pos ratR ratPos ratOF one_ne k
  have i := ratOF.mul_inv _ hc.2
  show ratR.mul (castN ratR (k + 1)) (ratR.mul (ratR.mul (cfQ k) ratR.one) (ratOF.inv (castN ratR (k + 1)))) = cfQ k
  generalize ratOF.inv (castN ratR (k + 1)) = v at i ⊢
  generalize castN ratR (k + 1) = c at i ⊢
  generalize cfQ k = f
  refine Eq.trans (b := ratR.mul f (ratR.mul c v)) (by lib_ring) ?_
  rw [i]
  lib_ring

theorem tk_succ (x : Q) (k : Nat) : ratR.mul (cN ratR (k + 1)) (tk x (k + 1)) = ratR.mul (tk x k) x := by
  have a := cf_succ k
  unfold tk
  show ratR.mul (cN ratR (k + 1)) (ratR.mul (cfQ (k + 1)) (ratR.mul (pwR ratR x k) x)) = _
  rw [← a]
  generalize cN ratR (k + 1) = c
  generalize cfQ (k + 1) = f
  generalize pwR ratR x k = p
  lib_ring

/-- **E_N(x) = N! ex N x** -/
theorem E_ex (x : Q) : ∀ N, PolyJensen.E ratR x N = ratR.mul (qN (factN N)) (ex N x)
  | 0 => by
    show ratR.one = ratR.mul (qN (0 + 1)) (ratR.add ratR.zero (ratR.mul ratR.one ratR.one))
    rw [qN_succ, qN_zero]
    lib_ring
  | N + 1 => by
    have i : ratR.mul (qN (factN (N + 1))) (cfQ (N + 1)) = ratR.one := by
      rw [cfQ_fact]
      refine mul_invQ _ ?_
      have p : ∀ n, ∃ m, factN n = m + 1 := fun n => by
        induction n with
        | zero => exact ⟨0, rfl⟩
        | succ n ih =>
          obtain ⟨m, e⟩ := ih
          refine ⟨n * m + n + m, ?_⟩
          show (n + 1) * factN n = _
          rw [e]
          lib_nat
      obtain ⟨m, e⟩ := p (N + 1)
      rw [e]
      exact qN_ne m
    show ratR.add (pwR ratR x (N + 1)) (ratR.mul (cN ratR (N + 1)) (PolyJensen.E ratR x N)) =
      ratR.mul (qN (factN (N + 1))) (ratR.add (ex N x) (ratR.mul (cfQ (N + 1)) (pwR ratR x (N + 1))))
    refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul (qN (factN (N + 1))) (cfQ (N + 1))) (pwR ratR x (N + 1)))
      (ratR.mul (qN (factN (N + 1))) (ex N x))) ?_ ?_
    · rw [i, E_ex x N, show factN (N + 1) = (N + 1) * factN N from rfl, qN_mul, HaarPos.cN_q]
      generalize pwR ratR x (N + 1) = p
      generalize qN (N + 1) = a
      generalize qN (factN N) = b
      generalize ex N x = z
      lib_ring
    · generalize pwR ratR x (N + 1) = p
      generalize cfQ (N + 1) = a
      generalize qN (factN (N + 1)) = b
      generalize ex N x = z
      lib_ring

/-- **the product of two truncated exponentials** -/
theorem ex_mul (N M : Nat) (x y : Q) (hx : ratO.le ratR.zero x) (hy : ratO.le ratR.zero y) :
    ratO.le (ratR.mul (ex N x) (ex M y)) (ex (N + M) (ratR.add x y)) := by
  have s := rect_le_tri ratR ratO (tk y) (tk_nn y hy) N (tk x) (tk_nn x hx) M
  rw [← tri_eq ratR] at s
  have e : sumR ratR (conv ratR (tk x) (tk y)) (N + M + 1) = ex (N + M) (ratR.add x y) :=
    sumR_ext ratR _ _ (fun n => (lawQ x y n).symm) _
  rw [e] at s
  exact s

theorem ex_one : ex 1 ratR.one = ratR.add ratR.one ratR.one := by
  have c1 : cfQ 1 = ratR.one := by
    have a := cf_succ 0
    have o : cN ratR (0 + 1) = ratR.one := SU2CharExp.cN_one ratR
    rw [o] at a
    refine Eq.trans ?_ a
    show cfQ (0 + 1) = ratR.mul ratR.one (cfQ (0 + 1))
    lib_ring
  show ratR.add (ratR.add ratR.zero (ratR.mul ratR.one ratR.one)) (ratR.mul (cfQ 1) (ratR.mul ratR.one ratR.one)) = _
  rw [c1]
  lib_ring

/-- **2^d ≤ ex d d** -/
theorem ex_two : ∀ d, ratO.le (cN ratR (2 ^ d)) (ex d (cN ratR d))
  | 0 => by
    show ratO.le (ratR.add ratR.one ratR.zero) (ratR.add ratR.zero (ratR.mul ratR.one ratR.one))
    exact R2aAbs.leq ratR ratO _ _ (by lib_ring)
  | d + 1 => by
    have ih := ex_two d
    have m := ex_mul d 1 (cN ratR d) ratR.one (B2Box.cN_nn ratR ratO one_nn d) one_nn
    rw [ex_one, ratR.add_comm (cN ratR d) ratR.one] at m
    refine ratO.le_trans _ _ _ ?_ m
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ratO.mul_le_mul_right _ _ _ ih (nn_add ratR ratO one_nn one_nn))
    rw [show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by
      show 2 ^ d * 2 = _
      lib_nat, cN_add]
    generalize cN ratR (2 ^ d) = z
    lib_ring

/-- the terms halve from n on when 2x ≤ n+1 -/
theorem tk_half (x : Q) (hx : ratO.le ratR.zero x) (n : Nat) (h : ratO.le (ratR.add x x) (cN ratR (n + 1))) (j : Nat) :
    ratO.le (ratR.add (tk x (n + j + 1)) (tk x (n + j + 1))) (tk x (n + j)) := by
  have p : YMChain.Pos ratR ratO (cN ratR (n + j + 1)) := SU2CharExp.pos_of_ge_one ratR ratO one_nn one_ne _ (Nat.succ_le_succ (Nat.zero_le _))
  have g := ratO.le_trans _ _ _ h (SU2CharExp.cN_mono ratR ratO one_nn (n + 1) (n + j + 1) (Nat.succ_le_succ (Nat.le_add_right n j)))
  apply VThetaLo.le_of_sub_nn ratR ratO
  apply B2Box.nn_cancel ratR ratO _ _ p
  refine ratO.le_trans _ _ _ (ratO.mul_nonneg _ _ (tk_nn x hx (n + j)) (UVRec.to_sub ratR ratO _ _ g)) (R2aAbs.leq ratR ratO _ _ ?_)
  have s := tk_succ x (n + j)
  generalize tk x (n + j + 1) = a at s ⊢
  generalize tk x (n + j) = b at s ⊢
  generalize cN ratR (n + j + 1) = c at s ⊢
  refine Eq.trans (b := ratR.add (ratR.mul c b) (ratR.neg (ratR.add (ratR.mul b x) (ratR.mul b x)))) (by lib_ring) ?_
  rw [← s]
  lib_ring

theorem ex_tail_aux (x : Q) (hx : ratO.le ratR.zero x) (n : Nat) (h : ratO.le (ratR.add x x) (cN ratR (n + 1))) : ∀ J,
    ratO.le (ratR.add (ex (n + J) x) (tk x (n + J))) (ratR.add (ex n x) (tk x n))
  | 0 => ratO.le_refl _
  | J + 1 => by
    have ih := ex_tail_aux x hx n h J
    have s := ratO.add_le_add _ _ _ _ (ratO.le_refl (ex (n + J) x)) (tk_half x hx n h J)
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ratO.le_trans _ _ _ s ih)
    show ratR.add (ratR.add (ex (n + J) x) (tk x (n + J + 1))) (tk x (n + J + 1)) = _
    generalize ex (n + J) x = a
    generalize tk x (n + J + 1) = b
    lib_ring

/-- **the tail costs a factor 2** -/
theorem ex_tail (x : Q) (hx : ratO.le ratR.zero x) (n : Nat) (h : ratO.le (ratR.add x x) (cN ratR (n + 1))) (J : Nat) :
    ratO.le (ex (n + J) x) (ratR.add (ex n x) (ex n x)) := by
  have a := ex_tail_aux x hx n h J
  have t : ratO.le (tk x n) (ex n x) := by
    have q := le_add_r ratR ratO (tk x n) (ExpProdTail.sumR_nn ratR ratO (tk x) (tk_nn x hx) n)
    rw [ratR.add_comm] at q
    exact q
  exact ratO.le_trans _ _ _ (le_add_r ratR ratO _ (tk_nn x hx (n + J))) (ratO.le_trans _ _ _ a (ratO.add_le_add _ _ _ _ (ratO.le_refl _) t))

/-- **a shift of the argument by d+1 gains the factor 2^d** -/
theorem ex_gain (x : Q) (hx : ratO.le ratR.zero x) (n d : Nat) (h : ratO.le (ratR.add x x) (cN ratR (n + 1))) :
    ratO.le (ratR.mul (cN ratR (2 ^ d)) (ex (n + (d + 1)) x)) (ex (n + (d + 1)) (ratR.add x (cN ratR (d + 1)))) := by
  have t := mul_le_l ratR ratO (cN ratR (2 ^ d)) (B2Box.cN_nn ratR ratO one_nn _) (ex_tail x hx n h (d + 1))
  have g := mul_le_l ratR ratO (ex n x) (ex_nn n x hx) (ex_two (d + 1))
  refine ratO.le_trans _ _ _ t (ratO.le_trans _ _ _ (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) g)
    (ex_mul n (d + 1) x (cN ratR (d + 1)) hx (B2Box.cN_nn ratR ratO one_nn _)))
  rw [show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by
    show 2 ^ d * 2 = _
    lib_nat, cN_add]
  generalize cN ratR (2 ^ d) = z
  generalize ex n x = y
  lib_ring

end ExpGain

#print axioms ExpGain.cf_succ
#print axioms ExpGain.E_ex
#print axioms ExpGain.ex_mul
#print axioms ExpGain.ex_two
#print axioms ExpGain.tk_half
#print axioms ExpGain.ex_tail
#print axioms ExpGain.ex_gain
