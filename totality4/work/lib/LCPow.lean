/-
  lib/LCPow.lean — T46 shared library: power chains of positive log-concave sequences (ordered ring, no division).

    lc_pow   a_k > 0 (k ≤ N), a_k a_{k+2} ≤ a_{k+1}² (k + 2 ≤ N)  ⇒  a_0 · a_{k+1}^k ≤ a_k^{k+1}   (k + 1 ≤ N)
  With a_k = k!(n−k)! e_k this is Maclaurin's inequality E_k^{1/k} ≥ E_{k+1}^{1/(k+1)}.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NewtonRev
import lib.ChebPow

namespace LibLCPow
open DetChain LibRing YMChain LibPascalLC LibNewtonRev LibEsymRev LibChebPow

variable {R : Type} (K : CRing R) (O : ORing K)

theorem pw_add3 (x : R) (a : Nat) : ∀ b, pw K x (a + b) = K.mul (pw K x a) (pw K x b)
  | 0 => by show pw K x a = K.mul (pw K x a) K.one; lib_ring
  | b + 1 => by
    show K.mul (pw K x (a + b)) x = K.mul (pw K x a) (K.mul (pw K x b) x)
    rw [pw_add3 x a b]; lib_ring

/-- **Power chain of a positive log-concave sequence.** -/
theorem lc_pow (h10 : K.one ≠ K.zero) (a : Nat → R) (N : Nat)
    (hpos : ∀ k, k ≤ N → O.le K.zero (a k) ∧ a k ≠ K.zero)
    (hlc : ∀ k, k + 2 ≤ N → O.le (K.mul (a k) (a (k + 2))) (K.mul (a (k + 1)) (a (k + 1)))) :
    ∀ k, k + 1 ≤ N → O.le (K.mul (a 0) (pw K (a (k + 1)) k)) (pw K (a k) (k + 1))
  | 0, _ => congr_le K O (show a 0 = K.mul (a 0) K.one by lib_ring) (show a 0 = K.mul K.one (a 0) by lib_ring) (O.le_refl (a 0))
  | k + 1, hk => by
    have hk' : k + 1 ≤ N := Nat.le_trans (Nat.le_succ _) hk
    have ih := lc_pow h10 a N hpos hlc k hk'
    have p0 := hpos k (Nat.le_trans (Nat.le_succ k) hk')
    have p1 := hpos (k + 1) hk'
    have p2 := hpos (k + 2) hk
    -- (a_k a_{k+2})^{k+1} ≤ (a_{k+1}²)^{k+1}
    have hlcp := pw_mono K O _ _ (O.mul_nonneg _ _ p0.1 p2.1) (hlc k hk) (k + 1)
    rw [pw_mul2, pw_mul2] at hlcp
    -- a_0 a_{k+1}^k a_{k+2}^{k+1} ≤ a_k^{k+1} a_{k+2}^{k+1}
    have h1 := O.mul_le_mul_right _ _ (pw K (a (k + 2)) (k + 1)) ih (pw_nonneg K O _ p2.1 _)
    have h2 := O.le_trans _ _ _ h1 hlcp
    -- cancel a_{k+1}^k
    let c := pw K (a (k + 1)) k
    have hc0 : O.le K.zero c := pw_nonneg K O _ p1.1 k
    have hc : c ≠ K.zero := pw_ne K O _ h10 p1.2 k
    apply O.pos_cancel _ _ c hc0 hc
    change O.le _ (K.mul (K.mul (pw K (a (k + 1)) k) (a (k + 1))) (K.mul (pw K (a (k + 1)) k) (a (k + 1)))) at h2
    change O.le (K.mul (K.mul (a 0) (pw K (a (k + 2)) (k + 1))) (pw K (a (k + 1)) k))
      (K.mul (K.mul (K.mul (pw K (a (k + 1)) k) (a (k + 1))) (a (k + 1))) (pw K (a (k + 1)) k))
    exact congr_le K O (by lib_ring) (by lib_ring) h2

end LibLCPow

#print axioms LibLCPow.lc_pow

#print axioms LibLCPow.pw_add3
