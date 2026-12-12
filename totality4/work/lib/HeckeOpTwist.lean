/-
  lib/HeckeOpTwist.lean — T46 shared library (G1490, agent1 T51): twisting the divisor-sum Hecke operators.

    op_twist   χ completely multiplicative, c' (d) = χ(d)²c(d):
                 (T'_n (χ·a))(x) = χ(n)·χ(x)·(T_n a)(x)     (every sequence a, every n, x)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeOpMul
import lib.HeckeTwist

namespace LibHeckeOpTwist
open DetChain LibRing LibSum LibDivs LibDivSum LibFastGcd LibCRTList LibHeckeOpMul LibHeckeTwist

variable {R : Type} (K : CRing R)

theorem op_twist (c a χ : Nat → R) (hχ : ∀ x y, χ (x * y) = K.mul (χ x) (χ y)) (n x : Nat) :
    T K (fun d => K.mul (K.mul (χ d) (χ d)) (c d)) n (tw K χ a) x = K.mul (K.mul (χ n) (χ x)) (T K c n a x) := by
  show sum (toSemi K) (fun d => K.mul (K.mul (K.mul (χ d) (χ d)) (c d)) (K.mul (χ (cof x d * cof n d)) (a (cof x d * cof n d))))
      (divs (fgcd x n))
    = K.mul (K.mul (χ n) (χ x)) (sum (toSemi K) (fun d => K.mul (c d) (a (cof x d * cof n d))) (divs (fgcd x n)))
  refine Eq.trans ?_ (mul_sum (toSemi K) _ _ _).symm
  refine sum_ext_mem (toSemi K) _ _ _ (fun d hd => ?_)
  obtain ⟨p1, q1⟩ := mem_divs hd
  have ex : d * cof x d = x := cof_spec p1 (dvd_trans' q1 (fgcd_dvd_left x n))
  have en : d * cof n d = n := cof_spec p1 (dvd_trans' q1 (fgcd_dvd_right x n))
  show _ = K.mul (K.mul (χ n) (χ x)) (K.mul (c d) (a (cof x d * cof n d)))
  have hx' : χ x = K.mul (χ d) (χ (cof x d)) := by rw [← hχ, ex]
  have hn' : χ n = K.mul (χ d) (χ (cof n d)) := by rw [← hχ, en]
  rw [hx', hn', hχ (cof x d) (cof n d)]
  generalize χ d = D
  generalize χ (cof x d) = U
  generalize χ (cof n d) = V
  generalize c d = C
  generalize a (cof x d * cof n d) = A
  lib_ring

end LibHeckeOpTwist

#print axioms LibHeckeOpTwist.op_twist
