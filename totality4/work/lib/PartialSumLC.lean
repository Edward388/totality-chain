/-
  lib/PartialSumLC.lean — T46 shared library (G1351): partial sums of a positive log-concave sequence.

  Ordered commutative ring (YMChain.ORing) with 1 ≠ 0; a with a_k > 0 and a_k a_(k+2) ≤ a_(k+1)²:
    psum a n        S_n = Σ_(i ≤ n) a_i   (= (1 ⋆ a)_n)
    psum_succ       S_(n+1) = S_n + a_(n+1)
    psum_lc         S_n S_(n+2) ≤ S_(n+1)²
  (LibLCConv.conv_logconcave with the constant sequence 1.) Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LCConv
import lib.LCBinom

namespace LibPartialSumLC
open DetChain LibRing LibNewton YMChain LibLCConv LibLCBinom

variable {R : Type} (K : CRing R) (O : ORing K)

/-- Partial sums S_n = Σ_(i ≤ n) a_i. -/
def psum (a : Nat → R) (n : Nat) : R := cv K (fun _ => K.one) a n

theorem cv_one_succ : ∀ (n : Nat) (a : Nat → R), cv K (fun _ => K.one) a (n + 1) = K.add (cv K (fun _ => K.one) a n) (a (n + 1))
  | 0, a => by
    show K.add (K.mul K.one (a 1)) (K.mul K.one (a 0)) = K.add (K.mul K.one (a 0)) (a 1); lib_ring
  | n + 1, a => by
    show K.add (K.mul K.one (a (n + 1 + 1))) (cv K (fun _ => K.one) a (n + 1))
      = K.add (K.add (K.mul K.one (a (n + 1))) (cv K (fun _ => K.one) a n)) (a (n + 1 + 1))
    rw [cv_one_succ n a]; lib_ring

theorem psum_succ (a : Nat → R) (n : Nat) : psum K a (n + 1) = K.add (psum K a n) (a (n + 1)) := cv_one_succ K n a

/-- **Partial sums of a positive log-concave sequence are log-concave.** -/
theorem psum_lc (h10 : K.one ≠ K.zero) (a : Nat → R)
    (ha : ∀ n, Pos K O (a n)) (hla : ∀ n, O.le (K.mul (a n) (a (n + 2))) (K.mul (a (n + 1)) (a (n + 1)))) (n : Nat) :
    O.le (K.mul (psum K a n) (psum K a (n + 2))) (K.mul (psum K a (n + 1)) (psum K a (n + 1))) :=
  conv_logconcave K O a (fun _ => K.one) ha hla (fun _ => one_pos K O h10) (fun _ => O.le_refl _) n

end LibPartialSumLC

#print axioms LibPartialSumLC.psum_succ
#print axioms LibPartialSumLC.psum_lc

#print axioms LibPartialSumLC.cv_one_succ
