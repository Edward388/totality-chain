/-
  lib/PowTrunc.lean — T46 shared library (G1983, for agent3 T45 G56e-4b4c (5) "W_f^{4f} ≤ P₃(f,τ)^{−4}", division-free):
  a power whose base times (1 + τ) is at most one is at most the reciprocal of every binomial truncation.

    pw_mul_eq      (ab)^m = a^m b^m                                         (any commutative ring)
    pow_scale_le   0 ≤ a, 0 ≤ τ, a(1+τ) ≤ 1 ⇒ a^m (1+τ)^m ≤ 1
    pow_trunc_le   0 ≤ a, 0 ≤ τ, a(1+τ) ≤ 1 ⇒ a^m · Σ_{i ≤ k} C(m,i) τ^i ≤ 1     (every k)
    pow_trunc_pow  the same with the j-th power: (a^m)^j · (Σ_{i ≤ k} C(m,i) τ^i)^j ≤ 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.BonfRem

namespace LibPowTrunc
open DetChain LibRing YMChain LibBinom LibBinomTruncK

variable {R : Type} (K : CRing R)

theorem pw_mul_eq (a b : R) : ∀ m, pw K (K.mul a b) m = K.mul (pw K a m) (pw K b m)
  | 0 => by show K.one = K.mul K.one K.one; lib_ring
  | m + 1 => by
    show K.mul (pw K (K.mul a b) m) (K.mul a b) = K.mul (K.mul (pw K a m) a) (K.mul (pw K b m) b)
    rw [pw_mul_eq a b m]; lib_ring

section Ord
variable (O : ORing K)

theorem pow_scale_le (h1 : O.le K.zero K.one) (a t : R) (ha : O.le K.zero a) (ht : O.le K.zero t)
    (hat : O.le (K.mul a (K.add K.one t)) K.one) (m : Nat) :
    O.le (K.mul (pw K a m) (pw K (K.add K.one t) m)) K.one := by
  rw [← pw_mul_eq K a (K.add K.one t) m]
  exact LibBonfRem.pw_le_one K O h1 _ (O.mul_nonneg _ _ ha (add_nn K O _ _ h1 ht)) hat m

/-- **Power times truncation.** a ≥ 0, τ ≥ 0, a(1+τ) ≤ 1 ⇒ a^m Σ_{i≤k} C(m,i) τ^i ≤ 1. -/
theorem pow_trunc_le (h1 : O.le K.zero K.one) (a t : R) (ha : O.le K.zero a) (ht : O.le K.zero t)
    (hat : O.le (K.mul a (K.add K.one t)) K.one) (m k : Nat) :
    O.le (K.mul (pw K a m) (st K t m k)) K.one := by
  have s := O.mul_le_mul_right _ _ _ (st_le K O h1 t ht m k) (LibChebPow.pw_nonneg K O a ha m)
  have e1 : K.mul (st K t m k) (pw K a m) = K.mul (pw K a m) (st K t m k) := K.mul_comm _ _
  have e2 : K.mul (pw K (K.add K.one t) m) (pw K a m) = K.mul (pw K a m) (pw K (K.add K.one t) m) := K.mul_comm _ _
  rw [e1, e2] at s
  exact O.le_trans _ _ _ s (pow_scale_le K O h1 a t ha ht hat m)

/-- j-th power of the same: (a^m)^j (Σ_{i≤k} C(m,i)τ^i)^j ≤ 1. -/
theorem pow_trunc_pow (h1 : O.le K.zero K.one) (a t : R) (ha : O.le K.zero a) (ht : O.le K.zero t)
    (hat : O.le (K.mul a (K.add K.one t)) K.one) (m k j : Nat) :
    O.le (K.mul (pw K (pw K a m) j) (pw K (st K t m k) j)) K.one := by
  rw [← pw_mul_eq K _ _ j]
  have hs : O.le K.zero (st K t m k) := by rw [st_hb K t m k]; exact hb_nn K O K.one t h1 ht h1 m k
  exact LibBonfRem.pw_le_one K O h1 _ (O.mul_nonneg _ _ (LibChebPow.pw_nonneg K O a ha m) hs)
    (pow_trunc_le K O h1 a t ha ht hat m k) j

end Ord

end LibPowTrunc

#print axioms LibPowTrunc.pw_mul_eq
#print axioms LibPowTrunc.pow_scale_le
#print axioms LibPowTrunc.pow_trunc_le
#print axioms LibPowTrunc.pow_trunc_pow
