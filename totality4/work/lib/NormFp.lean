/-
  lib/NormFp.lean — T46 shared library: the norm c · c^p ⋯ c^(p^(e−1)) in characteristic p.
    nrmF c e      nrmF c 0 = 1, nrmF c (e+1) = c · (nrmF c e)^p
    nrm_mul       multiplicative
    nrm_succ'     nrmF c (e+1) = nrmF c e · c^(p^e)
    nrm_fixed     no zero divisors, c^(p^e) = c ⇒ (nrmF c e)^p = nrmF c e
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TraceFp

namespace LibNormFp
open DetChain LibRing

variable {R : Type} (K : CRing R) (k : Nat)

/-- c · c^p ⋯ c^(p^(e−1)) -/
def nrmF (c : R) : Nat → R
  | 0 => K.one
  | e + 1 => K.mul c (pw K (nrmF c e) (k + 1))

/-- **Multiplicativity of the norm.** -/
theorem nrm_mul (a b : R) : ∀ e, nrmF K k (K.mul a b) e = K.mul (nrmF K k a e) (nrmF K k b e)
  | 0 => by show K.one = K.mul K.one K.one; lib_ring
  | e + 1 => by
    show K.mul (K.mul a b) (pw K (nrmF K k (K.mul a b) e) (k + 1)) =
      K.mul (K.mul a (pw K (nrmF K k a e) (k + 1))) (K.mul b (pw K (nrmF K k b e) (k + 1)))
    rw [nrm_mul a b e, LibEuler.mul_pw_r]
    generalize pw K (nrmF K k a e) (k + 1) = u; generalize pw K (nrmF K k b e) (k + 1) = v; lib_ring

theorem nrm_succ' (c : R) : ∀ e, nrmF K k c (e + 1) = K.mul (nrmF K k c e) (pw K c ((k + 1) ^ e))
  | 0 => by
    show K.mul c (pw K K.one (k + 1)) = K.mul K.one (pw K c 1)
    rw [LibPtFrobRoot.pw_one, LibNegOneSq.pw_one_n]; lib_ring
  | e + 1 => by
    show K.mul c (pw K (nrmF K k c (e + 1)) (k + 1)) =
      K.mul (K.mul c (pw K (nrmF K k c e) (k + 1))) (pw K c ((k + 1) ^ (e + 1)))
    rw [nrm_succ' c e, LibEuler.mul_pw_r, show (k + 1) ^ (e + 1) = (k + 1) ^ e * (k + 1) from rfl, LibEuler.pw_mul_r]
    generalize pw K (nrmF K k c e) (k + 1) = u; generalize pw K (pw K c ((k + 1) ^ e)) (k + 1) = v; lib_ring

theorem nrm_zero_fixed : ∀ e, pw K (nrmF K k K.zero e) (k + 1) = nrmF K k K.zero e
  | 0 => LibNegOneSq.pw_one_n K (k + 1)
  | e + 1 => by
    show pw K (K.mul K.zero (pw K (nrmF K k K.zero e) (k + 1))) (k + 1) = K.mul K.zero (pw K (nrmF K k K.zero e) (k + 1))
    rw [show K.mul K.zero (pw K (nrmF K k K.zero e) (k + 1)) = K.zero by lib_ring]
    exact LibPtFrob.fr_zero K k

/-- **c^(p^e) = c ⇒ the norm is fixed by the Frobenius** (no zero divisors). -/
theorem nrm_fixed (hK : NoZD K) (c : R) (e : Nat) (h : pw K c ((k + 1) ^ e) = c) :
    pw K (nrmF K k c e) (k + 1) = nrmF K k c e := by
  have h1 := nrm_succ' K k c e
  rw [h] at h1
  have h2 : nrmF K k c (e + 1) = K.mul c (pw K (nrmF K k c e) (k + 1)) := rfl
  have h0 : K.mul c (K.add (pw K (nrmF K k c e) (k + 1)) (K.neg (nrmF K k c e))) = K.zero := by
    have : K.mul c (K.add (pw K (nrmF K k c e) (k + 1)) (K.neg (nrmF K k c e))) =
        K.add (K.mul c (pw K (nrmF K k c e) (k + 1))) (K.neg (K.mul (nrmF K k c e) c)) := by
      generalize pw K (nrmF K k c e) (k + 1) = u; generalize nrmF K k c e = v; lib_ring
    rw [this, ← h2, h1]; generalize nrmF K k c e = v; lib_ring
  cases hK _ _ h0 with
  | inl hc0 => rw [hc0]; exact nrm_zero_fixed K k e
  | inr hd =>
    have : pw K (nrmF K k c e) (k + 1) = K.add (K.add (pw K (nrmF K k c e) (k + 1)) (K.neg (nrmF K k c e))) (nrmF K k c e) := by
      generalize pw K (nrmF K k c e) (k + 1) = u; generalize nrmF K k c e = v; lib_ring
    rw [this, hd]; lib_ring

end LibNormFp

#print axioms LibNormFp.nrm_mul
#print axioms LibNormFp.nrm_succ'
#print axioms LibNormFp.nrm_zero_fixed
#print axioms LibNormFp.nrm_fixed
