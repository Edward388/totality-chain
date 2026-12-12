/-
  lib/AddH90.lean — T46 shared library: additive Hilbert 90 with an explicit witness (characteristic p).
  With Tr_j (LibASFrob.trc), S_j(θ) = Σ_(i<j) θ^(p^i) (LibConjSum.conjSum) and
    bA a θ e = Σ_(j<e) Tr_j(a) · θ^(p^j):
    bA_step     (bA e)^p = bA (e+1) − a · S_(e+1)(θ) + a θ
    add_h90     Tr_e(a) = 0, S_e(θ) = 1, θ^(p^e) = θ ⇒ bA e − (bA e)^p = a
    add_h90_as  under the same hypotheses c = −bA e satisfies c^p − c = a
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.H90Unit

namespace LibAddH90
open DetChain LibRing LibASFrob LibConjSum

variable {R : Type} (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

/-- Σ_(j<e) Tr_j(a) θ^(p^j). -/
def bA (a θ : R) : Nat → R
  | 0 => K.zero
  | e + 1 => K.add (bA a θ e) (K.mul (trc K k a e) (pw K θ ((k + 1) ^ e)))

include hp hc in
theorem bA_step (a θ : R) : ∀ e, pw K (bA K k a θ e) (k + 1) =
    K.add (K.add (bA K k a θ (e + 1)) (K.neg (K.mul a (conjSum K k θ (e + 1))))) (K.mul a θ)
  | 0 => by
    show pw K K.zero (k + 1) =
      K.add (K.add (K.add K.zero (K.mul K.zero (pw K θ 1))) (K.neg (K.mul a (K.add K.zero (pw K θ 1))))) (K.mul a θ)
    rw [show pw K K.zero (k + 1) = K.zero from LibPtFrob.fr_zero K k, LibPtFrobRoot.pw_one]; lib_ring
  | e + 1 => by
    have hs := bA_step a θ e
    show pw K (K.add (bA K k a θ e) (K.mul (trc K k a e) (pw K θ ((k + 1) ^ e)))) (k + 1) =
      K.add (K.add (K.add (bA K k a θ (e + 1)) (K.mul (K.add a (pw K (trc K k a e) (k + 1))) (pw K θ ((k + 1) ^ (e + 1)))))
        (K.neg (K.mul a (K.add (conjSum K k θ (e + 1)) (pw K θ ((k + 1) ^ (e + 1))))))) (K.mul a θ)
    rw [LibFrob.frob_add K k hp hc, LibEuler.mul_pw_r, ← LibEuler.pw_mul_r,
      show (k + 1) ^ e * (k + 1) = (k + 1) ^ (e + 1) from rfl, hs]
    generalize bA K k a θ (e + 1) = u; generalize pw K (trc K k a e) (k + 1) = v
    generalize pw K θ ((k + 1) ^ (e + 1)) = w; generalize conjSum K k θ (e + 1) = x
    lib_ring

include hp hc in
/-- **Additive Hilbert 90: b − b^p = a.** -/
theorem add_h90 (a θ : R) (e : Nat) (ha : trc K k a e = K.zero) (hS : conjSum K k θ e = K.one)
    (hθ : pw K θ ((k + 1) ^ e) = θ) : K.add (bA K k a θ e) (K.neg (pw K (bA K k a θ e) (k + 1))) = a := by
  rw [bA_step K k hp hc a θ e]
  show K.add (bA K k a θ e) (K.neg (K.add (K.add (K.add (bA K k a θ e) (K.mul (trc K k a e) (pw K θ ((k + 1) ^ e))))
    (K.neg (K.mul a (K.add (conjSum K k θ e) (pw K θ ((k + 1) ^ e)))))) (K.mul a θ))) = a
  rw [ha, hS, hθ]; generalize bA K k a θ e = u; lib_ring

include hp hc in
/-- **a = c^p − c with c = −b.** -/
theorem add_h90_as (a θ : R) (e : Nat) (ha : trc K k a e = K.zero) (hS : conjSum K k θ e = K.one)
    (hθ : pw K θ ((k + 1) ^ e) = θ) :
    K.add (pw K (K.neg (bA K k a θ e)) (k + 1)) (K.neg (K.neg (bA K k a θ e))) = a := by
  have h := add_h90 K k hp hc a θ e ha hS hθ
  rw [LibPtFrob.frob_neg K k hp hc]
  generalize bA K k a θ e = u at h ⊢; generalize pw K u (k + 1) = v at h ⊢
  rw [← h]; lib_ring

end LibAddH90

#print axioms LibAddH90.bA_step
#print axioms LibAddH90.add_h90
#print axioms LibAddH90.add_h90_as
