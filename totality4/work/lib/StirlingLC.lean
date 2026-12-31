/-
  lib/StirlingLC.lean — T46 shared library (G1357): unsigned Stirling numbers of the first kind are log-concave.

  Any ordered commutative ring (YMChain.ORing) with 1 ≠ 0. With rl n = [n−1, …, 1, 0] (images of naturals),
  s1 n j = e_j(0, 1, …, n−1) = c(n, n−j) (coefficient of x^(n−j) in x(x+1)⋯(x+n−1)):
    s1_zero, s1_succ     s1 n 0 = 1,  s1 (n+1) (j+1) = s1 n (j+1) + n · s1 n j      (recurrence)
    s1_nonneg            s1 n j ≥ 0
    s1_lc                s1 n j · s1 n (j+2) ≤ s1 n (j+1)²
  (LibNewtonCor.esym_lc_all.) Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NewtonCor
import lib.EsymTP2

namespace LibStirlingLC
open DetChain LibRing LibNewton YMChain

variable {R : Type} (K : CRing R) (O : ORing K)

/-- The list [n−1, …, 1, 0]. -/
def rl : Nat → List R
  | 0 => []
  | n + 1 => castN K n :: rl n

def s1 (n j : Nat) : R := esym K (rl K n) j

theorem s1_zero : ∀ n, s1 K n 0 = K.one
  | 0 => rfl
  | _ + 1 => rfl

theorem s1_succ (n j : Nat) : s1 K (n + 1) (j + 1) = K.add (s1 K n (j + 1)) (K.mul (castN K n) (s1 K n j)) := rfl

theorem rl_nonneg : ∀ n x, List.Mem x (rl K n) → O.le K.zero x
  | 0, _, h => nomatch h
  | n + 1, x, h => by
    cases h with
    | head => exact LibLCHeat.castN_nonneg K O n
    | tail _ h' => exact rl_nonneg n x h'

theorem s1_nonneg (n j : Nat) : O.le K.zero (s1 K n j) :=
  LibEsymTP2.esym_nn K O (rl K n) (rl_nonneg K O n) j

/-- **Stirling numbers of the first kind are log-concave.** -/
theorem s1_lc (h10 : K.one ≠ K.zero) (n j : Nat) :
    O.le (K.mul (s1 K n j) (s1 K n (j + 2))) (K.mul (s1 K n (j + 1)) (s1 K n (j + 1))) :=
  LibNewtonCor.esym_lc_all K O h10 (rl K n) j

end LibStirlingLC

#print axioms LibStirlingLC.s1_zero
#print axioms LibStirlingLC.s1_succ
#print axioms LibStirlingLC.s1_nonneg
#print axioms LibStirlingLC.s1_lc

#print axioms LibStirlingLC.rl_nonneg
