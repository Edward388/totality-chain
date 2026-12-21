/-
  lib/H90Witness.lean — T46 shared library: the Hilbert 90 witness for the Frobenius σ(c) = c^p in any degree e
  (characteristic p). With N_j(z) = z · z^p ⋯ z^(p^(j−1)) (lib/NormFp) and
    bW z θ e = Σ_(j<e) N_j(z) · θ^(p^j):
    bW_step    z · (bW z θ e)^p = bW z θ (e+1) − θ
    h90_gen    N_e(z) = 1 and θ^(p^e) = θ ⇒ z · (bW z θ e)^p = bW z θ e
    h90_one    the case θ = 1: z · (Σ_(j<e) N_j(z))^p = Σ_(j<e) N_j(z) when N_e(z) = 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ConjQuadZ

namespace LibH90Witness
open DetChain LibRing LibNormFp

variable {R : Type} (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

/-- Σ_(j<e) N_j(z) θ^(p^j). -/
def bW (z θ : R) : Nat → R
  | 0 => K.zero
  | e + 1 => K.add (bW z θ e) (K.mul (nrmF K k z e) (pw K θ ((k + 1) ^ e)))

include hp hc in
theorem bW_step (z θ : R) : ∀ e, K.mul z (pw K (bW K k z θ e) (k + 1)) = K.add (bW K k z θ (e + 1)) (K.neg θ)
  | 0 => by
    show K.mul z (pw K K.zero (k + 1)) = K.add (K.add K.zero (K.mul K.one (pw K θ 1))) (K.neg θ)
    rw [show pw K K.zero (k + 1) = K.zero from LibPtFrob.fr_zero K k, LibPtFrobRoot.pw_one]; lib_ring
  | e + 1 => by
    show K.mul z (pw K (K.add (bW K k z θ e) (K.mul (nrmF K k z e) (pw K θ ((k + 1) ^ e)))) (k + 1)) =
      K.add (K.add (bW K k z θ (e + 1)) (K.mul (K.mul z (pw K (nrmF K k z e) (k + 1))) (pw K θ ((k + 1) ^ (e + 1)))))
        (K.neg θ)
    have hs := bW_step z θ e
    rw [LibFrob.frob_add K k hp hc, LibEuler.mul_pw_r, ← LibEuler.pw_mul_r,
      show (k + 1) ^ e * (k + 1) = (k + 1) ^ (e + 1) from rfl]
    have e1 : K.mul z (K.add (pw K (bW K k z θ e) (k + 1)) (K.mul (pw K (nrmF K k z e) (k + 1)) (pw K θ ((k + 1) ^ (e + 1))))) =
        K.add (K.mul z (pw K (bW K k z θ e) (k + 1))) (K.mul (K.mul z (pw K (nrmF K k z e) (k + 1))) (pw K θ ((k + 1) ^ (e + 1)))) := by
      generalize pw K (bW K k z θ e) (k + 1) = u; generalize pw K (nrmF K k z e) (k + 1) = v
      generalize pw K θ ((k + 1) ^ (e + 1)) = w; lib_ring
    rw [e1, hs]
    generalize bW K k z θ (e + 1) = u; generalize K.mul (K.mul z (pw K (nrmF K k z e) (k + 1))) (pw K θ ((k + 1) ^ (e + 1))) = v
    lib_ring

include hp hc in
/-- **Hilbert 90 witness: N_e(z) = 1, θ^(p^e) = θ ⇒ z σ(b) = b.** -/
theorem h90_gen (z θ : R) (e : Nat) (hN : nrmF K k z e = K.one) (hθ : pw K θ ((k + 1) ^ e) = θ) :
    K.mul z (pw K (bW K k z θ e) (k + 1)) = bW K k z θ e := by
  rw [bW_step K k hp hc z θ e]
  show K.add (K.add (bW K k z θ e) (K.mul (nrmF K k z e) (pw K θ ((k + 1) ^ e)))) (K.neg θ) = _
  rw [hN, hθ]; generalize bW K k z θ e = u; lib_ring

include hp hc in
theorem h90_one (z : R) (e : Nat) (hN : nrmF K k z e = K.one) :
    K.mul z (pw K (bW K k z K.one e) (k + 1)) = bW K k z K.one e :=
  h90_gen K k hp hc z K.one e hN (LibNegOneSq.pw_one_n K _)

end LibH90Witness

#print axioms LibH90Witness.bW_step
#print axioms LibH90Witness.h90_gen
#print axioms LibH90Witness.h90_one
