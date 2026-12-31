/-
  lib/BinomRem.lean — T46 shared library (G1976, for agent3 T45 G56e-4b4c far tail): the remainder of the truncated
  binomial expansion is at most the next term times (1 + t)^n, for every order k.

    rem t n k      (1 + t)^n − Σ_{i ≤ k} C(n,i) t^i
    rem_pascal     rem (n+1) (k+1) = rem n (k+1) + t·rem n k                          (any commutative ring)
    rem_nn         t ≥ 0 ⇒ 0 ≤ rem t n k
    rem_le         t ≥ 0 ⇒ rem t n k ≤ C(n, k+1)·t^{k+1}·(1 + t)^n                     (ordered ring)
    pow_sub_one_le t ≥ 0 ⇒ (1 + t)^n − 1 ≤ n·t·(1 + t)^n                              (k = 0)
  Together with LibBinomTruncK.st_le: 0 ≤ (1+t)^n − Σ_{i≤k} C(n,i)t^i ≤ C(n,k+1) t^{k+1} (1+t)^n.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.BinomTruncK
import lib.BinomTrunc3

namespace LibBinomRem
open DetChain LibRing YMChain LibBinom LibBinomTruncK

variable {R : Type} (K : CRing R)

/-- Remainder (1 + t)^n − Σ_{i ≤ k} C(n,i) t^i. -/
def rem (t : R) (n k : Nat) : R := sub K (pw K (K.add K.one t) n) (st K t n k)

theorem rem_pascal (t : R) (n k : Nat) :
    rem K t (n + 1) (k + 1) = K.add (rem K t n (k + 1)) (K.mul t (rem K t n k)) := by
  unfold rem
  rw [st_pascal K t n k]
  show sub K (K.mul (pw K (K.add K.one t) n) (K.add K.one t)) _ = _
  unfold sub; lib_ring

theorem rem_zero (t : R) (n : Nat) :
    rem K t (n + 1) 0 = K.add (rem K t n 0) (K.mul t (pw K (K.add K.one t) n)) := by
  unfold rem
  show sub K (K.mul (pw K (K.add K.one t) n) (K.add K.one t)) K.one
    = K.add (sub K (pw K (K.add K.one t) n) K.one) (K.mul t (pw K (K.add K.one t) n))
  unfold sub; lib_ring

section Ord
variable (O : ORing K)

theorem le_add_nn (a b : R) (hb : O.le K.zero b) : O.le a (K.add a b) := by
  have h := O.add_le_add _ _ _ _ (O.le_refl a) hb
  have e : K.add a K.zero = a := by lib_ring
  rw [e] at h; exact h

theorem rem_nn (h1 : O.le K.zero K.one) (t : R) (ht : O.le K.zero t) (n k : Nat) : O.le K.zero (rem K t n k) := by
  have s := st_le K O h1 t ht n k
  have h := O.add_le_add _ _ _ _ s (O.le_refl (K.neg (st K t n k)))
  have e : K.add (st K t n k) (K.neg (st K t n k)) = K.zero := by lib_ring
  rw [e] at h; exact h

/-- c t^j (1+t)^n ≤ c t^j (1+t)^{n+1} for c, t ≥ 0. -/
theorem grow (h1 : O.le K.zero K.one) (t c : R) (ht : O.le K.zero t) (hc : O.le K.zero c) (j n : Nat) :
    O.le (K.mul c (K.mul (pw K t j) (pw K (K.add K.one t) n)))
      (K.mul c (K.mul (pw K t j) (pw K (K.add K.one t) (n + 1)))) := by
  have h1t : O.le K.zero (K.add K.one t) := LibBinomTruncK.add_nn K O _ _ h1 ht
  have hd : O.le K.zero (K.mul (K.mul c (K.mul (pw K t j) (pw K (K.add K.one t) n))) t) :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ hc (O.mul_nonneg _ _ (LibChebPow.pw_nonneg K O t ht j)
      (LibChebPow.pw_nonneg K O _ h1t n))) ht
  have h := le_add_nn K O (K.mul c (K.mul (pw K t j) (pw K (K.add K.one t) n))) _ hd
  have e : K.add (K.mul c (K.mul (pw K t j) (pw K (K.add K.one t) n)))
      (K.mul (K.mul c (K.mul (pw K t j) (pw K (K.add K.one t) n))) t)
      = K.mul c (K.mul (pw K t j) (pw K (K.add K.one t) (n + 1))) := by
    show _ = K.mul c (K.mul (pw K t j) (K.mul (pw K (K.add K.one t) n) (K.add K.one t))); lib_ring
  rw [e] at h; exact h

/-- **Remainder bound.** t ≥ 0 ⇒ (1+t)^n − Σ_{i≤k} C(n,i)t^i ≤ C(n,k+1)·t^{k+1}·(1+t)^n. -/
theorem rem_le (h1 : O.le K.zero K.one) (t : R) (ht : O.le K.zero t) : ∀ n k,
    O.le (rem K t n k) (K.mul (castN K (C n (k + 1))) (K.mul (pw K t (k + 1)) (pw K (K.add K.one t) n)))
  | 0, k => by
    have e1 : rem K t 0 k = K.zero := by
      unfold rem; rw [st_zero_n K t k]; show K.add K.one (K.neg K.one) = K.zero; lib_ring
    have e2 : K.mul (castN K (C 0 (k + 1))) (K.mul (pw K t (k + 1)) (pw K (K.add K.one t) 0)) = K.zero := by
      rw [show C 0 (k + 1) = 0 from rfl]; show K.mul K.zero _ = K.zero; lib_ring
    rw [e1, e2]; exact O.le_refl _
  | n + 1, 0 => by
    have ih := rem_le h1 t ht n 0
    have h := O.add_le_add _ _ _ _ ih (O.le_refl (K.mul t (pw K (K.add K.one t) n)))
    rw [← rem_zero K t n] at h
    have e : K.add (K.mul (castN K (C n 1)) (K.mul (pw K t 1) (pw K (K.add K.one t) n)))
        (K.mul t (pw K (K.add K.one t) n))
        = K.mul (castN K (C (n + 1) 1)) (K.mul (pw K t 1) (pw K (K.add K.one t) n)) := by
      rw [show C (n + 1) 1 = C n 0 + C n 1 from rfl, C_zero_right n, Nat.add_comm 1 (C n 1), castN_add K (C n 1) 1]
      show _ = K.mul (K.add (castN K (C n 1)) (K.add K.one K.zero)) (K.mul (K.mul K.one t) (pw K (K.add K.one t) n))
      show K.add (K.mul (castN K (C n 1)) (K.mul (K.mul K.one t) (pw K (K.add K.one t) n))) _ = _
      lib_ring
    rw [e] at h
    exact O.le_trans _ _ _ h (grow K O h1 t _ ht (LibLCHeat.castN_nonneg K O _) 1 n)
  | n + 1, k + 1 => by
    have ih1 := rem_le h1 t ht n (k + 1)
    have ih0 := O.mul_le_mul_right _ _ _ (rem_le h1 t ht n k) ht
    have h := O.add_le_add _ _ _ _ ih1 ih0
    have e1 : K.add (rem K t n (k + 1)) (K.mul (rem K t n k) t) = rem K t (n + 1) (k + 1) := by
      rw [rem_pascal K t n k]; lib_ring
    have e2 : K.add (K.mul (castN K (C n (k + 2))) (K.mul (pw K t (k + 2)) (pw K (K.add K.one t) n)))
        (K.mul (K.mul (castN K (C n (k + 1))) (K.mul (pw K t (k + 1)) (pw K (K.add K.one t) n))) t)
        = K.mul (castN K (C (n + 1) (k + 2))) (K.mul (pw K t (k + 2)) (pw K (K.add K.one t) n)) := by
      rw [show C (n + 1) (k + 2) = C n (k + 1) + C n (k + 2) from rfl, castN_add K (C n (k + 1)) (C n (k + 2))]
      show K.add (K.mul (castN K (C n (k + 2))) (K.mul (K.mul (pw K t (k + 1)) t) (pw K (K.add K.one t) n))) _
        = K.mul _ (K.mul (K.mul (pw K t (k + 1)) t) (pw K (K.add K.one t) n))
      lib_ring
    rw [e1, e2] at h
    exact O.le_trans _ _ _ h (grow K O h1 t _ ht (LibLCHeat.castN_nonneg K O _) (k + 2) n)

theorem C_one : ∀ n, C n 1 = n
  | 0 => rfl
  | m + 1 => by show C m 0 + C m 1 = m + 1; rw [C_zero_right m, C_one m]; exact Nat.add_comm 1 m

/-- k = 0: (1+t)^n − 1 ≤ n·t·(1+t)^n. -/
theorem pow_sub_one_le (h1 : O.le K.zero K.one) (t : R) (ht : O.le K.zero t) (n : Nat) :
    O.le (sub K (pw K (K.add K.one t) n) K.one) (K.mul (castN K n) (K.mul t (pw K (K.add K.one t) n))) := by
  have h := rem_le K O h1 t ht n 0
  rw [C_one n] at h
  have e2 : pw K t 1 = t := by show K.mul K.one t = t; lib_ring
  rw [e2] at h
  exact h

end Ord

end LibBinomRem

#print axioms LibBinomRem.rem_pascal
#print axioms LibBinomRem.rem_zero
#print axioms LibBinomRem.rem_nn
#print axioms LibBinomRem.grow
#print axioms LibBinomRem.rem_le
#print axioms LibBinomRem.pow_sub_one_le
#print axioms LibBinomRem.C_one

#print axioms LibBinomRem.le_add_nn
