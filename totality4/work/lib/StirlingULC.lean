/-
  lib/StirlingULC.lean — T46 shared library (G1358): Stirling numbers of the first kind are ultra log-concave.

  Ordered commutative ring (YMChain.ORing) with 1 ≠ 0, s1 n j = e_j(0, …, n−1) (LibStirlingLC):
    rl_length     |rl n| = n
    s1_ulc        n = j+1+m:  C(n,j+1)² s1 n j · s1 n (j+2) ≤ C(n,j) C(n,j+2) s1 n (j+1)²
  (LibNewtonBinom.newton_binom; Newton's inequalities for the list 0, 1, …, n−1.) Lean 4 core only, proofs by hand, no axioms.
-/
import lib.StirlingLC
import lib.NewtonBinom

namespace LibStirlingULC
open DetChain LibRing LibNewton YMChain LibBinom LibStirlingLC

variable {R : Type} (K : CRing R) (O : ORing K)

theorem rl_length : ∀ n, (rl K n).length = n
  | 0 => rfl
  | n + 1 => by show (rl K n).length + 1 = n + 1; rw [rl_length n]

/-- **Newton (ultra log-concave) form for Stirling numbers of the first kind.** -/
theorem s1_ulc (h10 : K.one ≠ K.zero) (j m : Nat) :
    O.le (K.mul (K.mul (castN K (C (j + 1 + m) (j + 1))) (castN K (C (j + 1 + m) (j + 1))))
        (K.mul (s1 K (j + 1 + m) j) (s1 K (j + 1 + m) (j + 2))))
      (K.mul (K.mul (castN K (C (j + 1 + m) j)) (castN K (C (j + 1 + m) (j + 2))))
        (K.mul (s1 K (j + 1 + m) (j + 1)) (s1 K (j + 1 + m) (j + 1)))) := by
  have h := LibNewtonBinom.newton_binom K O h10 j m (rl K (j + 1 + m)) (rl_length K _)
  rw [rl_length] at h
  exact h

end LibStirlingULC

#print axioms LibStirlingULC.rl_length
#print axioms LibStirlingULC.s1_ulc
