/-
  lib/HeckeRelTwist.lean — T46 shared library (G1476, agent1 T51): the Hecke relation for twists, and the weight factor.

    cw χ k d        c(d) = χ(d)·d^k  (nebentypus weight factor; k = weight − 1)
    cw_one, cw_mul  χ completely multiplicative with χ(1) = 1 ⇒ cw χ k completely multiplicative, cw χ k 1 = 1
    twist_rel       a normalized eigenvector of every T_p (factor c(p)), c and χ completely multiplicative,
                    χ(1) = c(1) = 1 ⇒ for 0 < m, n:
                      (χa)(m)·(χa)(n) = Σ_{d ∣ gcd(m,n)} χ(d)²c(d)·(χa)((m/d)·(n/d))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeRel
import lib.HeckeTwist

namespace LibHeckeRelTwist
open DetChain LibRing LibMod LibSum LibHeckeOp LibHeckeTwist LibPrimePow

variable {R : Type} (K : CRing R)

theorem pw_mul2 (a b : R) : ∀ n, pw K (K.mul a b) n = K.mul (pw K a n) (pw K b n)
  | 0 => by show K.one = K.mul K.one K.one; lib_ring
  | n + 1 => by
    show K.mul (pw K (K.mul a b) n) (K.mul a b) = K.mul (K.mul (pw K a n) a) (K.mul (pw K b n) b)
    rw [pw_mul2 a b n]
    generalize pw K a n = A
    generalize pw K b n = B
    lib_ring

theorem pw_one (k : Nat) : pw K K.one k = K.one := by
  induction k with
  | zero => rfl
  | succ k ih => show K.mul (pw K K.one k) K.one = K.one; rw [ih]; lib_ring

def cw (χ : Nat → R) (k d : Nat) : R := K.mul (χ d) (pw K (castN K d) k)

theorem cw_one (χ : Nat → R) (hχ1 : χ 1 = K.one) (k : Nat) : cw K χ k 1 = K.one := by
  unfold cw
  rw [hχ1, show castN K 1 = K.one by show K.add K.one K.zero = K.one; lib_ring, pw_one]
  lib_ring

theorem cw_mul (χ : Nat → R) (hχ : ∀ x y, χ (x * y) = K.mul (χ x) (χ y)) (k x y : Nat) :
    cw K χ k (x * y) = K.mul (cw K χ k x) (cw K χ k y) := by
  unfold cw
  rw [hχ, LibFrob.castN_mul K, pw_mul2]
  generalize χ x = A
  generalize χ y = B
  generalize pw K (castN K x) k = X
  generalize pw K (castN K y) k = Y
  lib_ring

theorem twist_rel (c a χ : Nat → R)
    (heig : ∀ q, Prime q → ∀ n, hk K q (c q) a n = K.mul (a q) (a n)) (h1 : a 1 = K.one)
    (hc1 : c 1 = K.one) (hcm : ∀ x y, c (x * y) = K.mul (c x) (c y))
    (hχ1 : χ 1 = K.one) (hχ : ∀ x y, χ (x * y) = K.mul (χ x) (χ y)) {m n : Nat} (hm : 0 < m) (hn : 0 < n) :
    K.mul (tw K χ a m) (tw K χ a n)
      = sum (toSemi K) (fun d => K.mul (K.mul (K.mul (χ d) (χ d)) (c d)) (tw K χ a (LibDivSum.cof m d * LibDivSum.cof n d)))
          (LibDivs.divs (LibFastGcd.fgcd m n)) :=
  LibHeckeRel.hecke_rel K (fun d => K.mul (K.mul (χ d) (χ d)) (c d)) (tw K χ a)
    (fun q hq k => eig_twist K (Nat.lt_trans (Nat.zero_lt_succ 0) hq.1) χ (hχ q) (c q) (a q) a (heig q hq) k)
    (by show K.mul (χ 1) (a 1) = K.one; rw [hχ1, h1]; lib_ring)
    (by show K.mul (K.mul (χ 1) (χ 1)) (c 1) = K.one; rw [hχ1, hc1]; lib_ring)
    (fun x y => by
      show K.mul (K.mul (χ (x * y)) (χ (x * y))) (c (x * y))
        = K.mul (K.mul (K.mul (χ x) (χ x)) (c x)) (K.mul (K.mul (χ y) (χ y)) (c y))
      rw [hχ, hcm]
      generalize χ x = A
      generalize χ y = B
      generalize c x = C
      generalize c y = D
      lib_ring)
    hm hn

end LibHeckeRelTwist

#print axioms LibHeckeRelTwist.pw_mul2
#print axioms LibHeckeRelTwist.pw_one
#print axioms LibHeckeRelTwist.cw_one
#print axioms LibHeckeRelTwist.cw_mul
#print axioms LibHeckeRelTwist.twist_rel
