/-
  lib/BinomTruncK.lean — T46 shared library (G1975, for agent3 T45 G56e-4b4c far tail): every truncation of the
  binomial expansion is a lower bound, for every order k (generalizes LibBinomTrunc3.tr3_le and BTail3.binLow).

    hb x v n k      homogeneous truncation Σ_{i ≤ k} C(n,i) x^{n−i} v^i, defined by Pascal's recursion
                    hb (n+1) (k+1) = x·hb n (k+1) + v·hb n k,   hb (n+1) 0 = x·hb n 0,   hb 0 k = 1
    hb_full         n ≤ k ⇒ hb x v n k = (x + v)^n                                  (any commutative ring)
    hb_le           x, v ≥ 0 ⇒ hb x v n k ≤ (x + v)^n                                (ordered ring)
    st t n k        Σ_{i ≤ k} C(n,i) t^i                                            (explicit coefficients)
    st_pascal       st (n+1) (k+1) = st n (k+1) + t·st n k                          (any commutative ring)
    st_hb           st t n k = hb 1 t n k
    st_le           t ≥ 0 ⇒ 1 + n t + C(n,2) t² + … + C(n,k) t^k ≤ (1 + t)^n           (every k)
    st_full         n ≤ k ⇒ st t n k = (1 + t)^n                                     (binomial theorem)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Binom
import lib.ChebPow

namespace LibBinomTruncK
open DetChain LibRing YMChain LibBinom

variable {R : Type} (K : CRing R)

/-- Homogeneous binomial truncation Σ_{i ≤ k} C(n,i) x^{n−i} v^i (Pascal recursion). -/
def hb (x v : R) : Nat → Nat → R
  | 0, _ => K.one
  | n + 1, 0 => K.mul x (hb x v n 0)
  | n + 1, k + 1 => K.add (K.mul x (hb x v n (k + 1))) (K.mul v (hb x v n k))

/-- Order k at least n: the whole expansion. -/
theorem hb_full (x v : R) : ∀ n k, n ≤ k → hb K x v n k = pw K (K.add x v) n
  | 0, _, _ => rfl
  | n + 1, 0, h => absurd h (Nat.not_succ_le_zero n)
  | n + 1, k + 1, h => by
    have h1 : n ≤ k + 1 := Nat.le_trans (Nat.le_succ n) h
    have h2 : n ≤ k := Nat.le_of_succ_le_succ h
    show K.add (K.mul x (hb K x v n (k + 1))) (K.mul v (hb K x v n k)) = K.mul (pw K (K.add x v) n) (K.add x v)
    rw [hb_full x v n (k + 1) h1, hb_full x v n k h2]
    lib_ring

/-- Explicit truncation Σ_{i ≤ k} C(n,i) t^i. -/
def st (t : R) (n : Nat) : Nat → R
  | 0 => K.one
  | k + 1 => K.add (st t n k) (K.mul (castN K (C n (k + 1))) (pw K t (k + 1)))

theorem st_zero_n (t : R) : ∀ k, st K t 0 k = K.one
  | 0 => rfl
  | k + 1 => by
    show K.add (st K t 0 k) (K.mul (castN K (C 0 (k + 1))) (pw K t (k + 1))) = K.one
    rw [st_zero_n t k, show C 0 (k + 1) = 0 from rfl]
    show K.add K.one (K.mul K.zero (pw K t (k + 1))) = K.one
    lib_ring

theorem st_n_zero (t : R) (n : Nat) : st K t n 0 = K.one := rfl

/-- Pascal's rule for the explicit truncation. -/
theorem st_pascal (t : R) (n : Nat) : ∀ k, st K t (n + 1) (k + 1) = K.add (st K t n (k + 1)) (K.mul t (st K t n k))
  | 0 => by
    show K.add K.one (K.mul (castN K (C (n + 1) 1)) (pw K t 1))
      = K.add (K.add K.one (K.mul (castN K (C n 1)) (pw K t 1))) (K.mul t K.one)
    rw [show C (n + 1) 1 = C n 0 + C n 1 from rfl, C_zero_right n, Nat.add_comm 1 (C n 1),
      castN_add K (C n 1) 1]
    show K.add K.one (K.mul (K.add (castN K (C n 1)) (K.add K.one K.zero)) (K.mul K.one t))
      = K.add (K.add K.one (K.mul (castN K (C n 1)) (K.mul K.one t))) (K.mul t K.one)
    lib_ring
  | k + 1 => by
    show K.add (st K t (n + 1) (k + 1)) (K.mul (castN K (C (n + 1) (k + 2))) (pw K t (k + 2)))
      = K.add (K.add (st K t n (k + 1)) (K.mul (castN K (C n (k + 2))) (pw K t (k + 2))))
          (K.mul t (K.add (st K t n k) (K.mul (castN K (C n (k + 1))) (pw K t (k + 1)))))
    rw [st_pascal t n k, show C (n + 1) (k + 2) = C n (k + 1) + C n (k + 2) from rfl,
      castN_add K (C n (k + 1)) (C n (k + 2))]
    show K.add (K.add (st K t n (k + 1)) (K.mul t (st K t n k)))
        (K.mul (K.add (castN K (C n (k + 1))) (castN K (C n (k + 2)))) (K.mul (pw K t (k + 1)) t))
      = K.add (K.add (st K t n (k + 1)) (K.mul (castN K (C n (k + 2))) (K.mul (pw K t (k + 1)) t)))
          (K.mul t (K.add (st K t n k) (K.mul (castN K (C n (k + 1))) (pw K t (k + 1)))))
    lib_ring

/-- The explicit truncation is the homogeneous one at x = 1. -/
theorem st_hb (t : R) : ∀ n k, st K t n k = hb K K.one t n k
  | 0, k => st_zero_n K t k
  | n + 1, 0 => by
    show K.one = K.mul K.one (hb K K.one t n 0)
    rw [← st_hb t n 0]
    show K.one = K.mul K.one K.one
    lib_ring
  | n + 1, k + 1 => by
    rw [st_pascal K t n k, st_hb t n (k + 1), st_hb t n k]
    show _ = K.add (K.mul K.one (hb K K.one t n (k + 1))) (K.mul t (hb K K.one t n k))
    lib_ring

/-- Binomial theorem: Σ_{i ≤ k} C(n,i) t^i = (1 + t)^n once k ≥ n. -/
theorem st_full (t : R) (n k : Nat) (h : n ≤ k) : st K t n k = pw K (K.add K.one t) n := by
  rw [st_hb K t n k]; exact hb_full K K.one t n k h

section Ord
variable (O : ORing K)

theorem add_nn (a b : R) (ha : O.le K.zero a) (hb : O.le K.zero b) : O.le K.zero (K.add a b) := by
  have h := O.add_le_add _ _ _ _ ha hb
  have e : K.add K.zero K.zero = K.zero := by lib_ring
  rw [e] at h; exact h

theorem hb_nn (x v : R) (hx : O.le K.zero x) (hv : O.le K.zero v) (h1 : O.le K.zero K.one) :
    ∀ n k, O.le K.zero (hb K x v n k)
  | 0, _ => h1
  | n + 1, 0 => O.mul_nonneg _ _ hx (hb_nn x v hx hv h1 n 0)
  | n + 1, k + 1 => add_nn K O _ _ (O.mul_nonneg _ _ hx (hb_nn x v hx hv h1 n (k + 1)))
      (O.mul_nonneg _ _ hv (hb_nn x v hx hv h1 n k))

/-- **Truncated binomial bound.** x, v ≥ 0 ⇒ Σ_{i ≤ k} C(n,i) x^{n−i} v^i ≤ (x + v)^n, every n and k. -/
theorem hb_le (x v : R) (hx : O.le K.zero x) (hv : O.le K.zero v) : ∀ n k, O.le (hb K x v n k) (pw K (K.add x v) n)
  | 0, _ => O.le_refl _
  | n + 1, 0 => by
    have ih := hb_le x v hx hv n 0
    have a := O.mul_le_mul_right _ _ _ ih hx
    have b : O.le K.zero (K.mul (pw K (K.add x v) n) v) :=
      O.mul_nonneg _ _ (LibChebPow.pw_nonneg K O _ (add_nn K O x v hx hv) n) hv
    have c := O.add_le_add _ _ _ _ a b
    have e1 : K.add (K.mul (hb K x v n 0) x) K.zero = hb K x v (n + 1) 0 := by
      show _ = K.mul x (hb K x v n 0); lib_ring
    have e2 : K.add (K.mul (pw K (K.add x v) n) x) (K.mul (pw K (K.add x v) n) v) = pw K (K.add x v) (n + 1) := by
      show _ = K.mul (pw K (K.add x v) n) (K.add x v); lib_ring
    rw [e1, e2] at c; exact c
  | n + 1, k + 1 => by
    have a := O.mul_le_mul_right _ _ _ (hb_le x v hx hv n (k + 1)) hx
    have b := O.mul_le_mul_right _ _ _ (hb_le x v hx hv n k) hv
    have c := O.add_le_add _ _ _ _ a b
    have e1 : K.add (K.mul (hb K x v n (k + 1)) x) (K.mul (hb K x v n k) v) = hb K x v (n + 1) (k + 1) := by
      show _ = K.add (K.mul x (hb K x v n (k + 1))) (K.mul v (hb K x v n k)); lib_ring
    have e2 : K.add (K.mul (pw K (K.add x v) n) x) (K.mul (pw K (K.add x v) n) v) = pw K (K.add x v) (n + 1) := by
      show _ = K.mul (pw K (K.add x v) n) (K.add x v); lib_ring
    rw [e1, e2] at c; exact c

/-- **Truncated binomial bound, explicit.** t ≥ 0 ⇒ Σ_{i ≤ k} C(n,i) t^i ≤ (1 + t)^n, every n and k. -/
theorem st_le (h1 : O.le K.zero K.one) (t : R) (ht : O.le K.zero t) (n k : Nat) :
    O.le (st K t n k) (pw K (K.add K.one t) n) := by
  rw [st_hb K t n k]; exact hb_le K O K.one t h1 ht n k

/-- One term alone: C(n,k) t^k ≤ (1 + t)^n (t ≥ 0). -/
theorem term_le (h1 : O.le K.zero K.one) (t : R) (ht : O.le K.zero t) (n k : Nat) :
    O.le (K.mul (castN K (C n (k + 1))) (pw K t (k + 1))) (pw K (K.add K.one t) n) := by
  have s := st_le K O h1 t ht n (k + 1)
  have hs : O.le K.zero (st K t n k) := by rw [st_hb K t n k]; exact hb_nn K O K.one t h1 ht h1 n k
  have a := O.add_le_add _ _ _ _ hs (O.le_refl (K.mul (castN K (C n (k + 1))) (pw K t (k + 1))))
  have e : K.add K.zero (K.mul (castN K (C n (k + 1))) (pw K t (k + 1)))
      = K.mul (castN K (C n (k + 1))) (pw K t (k + 1)) := by lib_ring
  rw [e] at a
  exact O.le_trans _ _ _ a s

end Ord

end LibBinomTruncK

#print axioms LibBinomTruncK.hb_full
#print axioms LibBinomTruncK.st_pascal
#print axioms LibBinomTruncK.st_hb
#print axioms LibBinomTruncK.st_full
#print axioms LibBinomTruncK.hb_le
#print axioms LibBinomTruncK.st_le
#print axioms LibBinomTruncK.term_le

#print axioms LibBinomTruncK.st_zero_n
#print axioms LibBinomTruncK.st_n_zero
#print axioms LibBinomTruncK.add_nn
#print axioms LibBinomTruncK.hb_nn
