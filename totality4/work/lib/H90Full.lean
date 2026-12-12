/-
  lib/H90Full.lean — T46 shared library: Hilbert 90 for the Frobenius in every degree (characteristic p = k+1 ≥ 2).
  If nonzero elements are invertible and F_(p^(e+1)) has more than p^e distinct elements in R (listed in L):
    nrm_zero_succ   N_(e+1)(0) = 0
    h90_full        N_(e+1)(z) = 1 ⇒ ∃ b t, b t = 1 ∧ z = b · t^p        (z = b / σ(b))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.BWNonzero

namespace LibH90Full
open DetChain LibRing LibNormFp LibH90Witness

variable {R : Type} [DecidableEq R] (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

omit [DecidableEq R] in
theorem nrm_zero_succ (e : Nat) : nrmF K k K.zero (e + 1) = K.zero := by
  show K.mul K.zero _ = K.zero; generalize pw K (nrmF K k K.zero e) (k + 1) = u; lib_ring

include hp hc in
/-- **Hilbert 90 in every degree.** -/
theorem h90_full (hK : NoZD K) (h10 : K.one ≠ K.zero) (hinv : ∀ x : R, x ≠ K.zero → ∃ y, K.mul x y = K.one)
    (k' : Nat) (hk : k = k' + 1) (e : Nat) (L : List R) (hd : LibPoly.Dist L) (hL : (k + 1) ^ e < L.length)
    (hfix : ∀ θ, θ ∈ L → pw K θ ((k + 1) ^ (e + 1)) = θ) (z : R) (hN : nrmF K k z (e + 1) = K.one) :
    ∃ b t : R, K.mul b t = K.one ∧ z = K.mul b (pw K t (k + 1)) := by
  have hz : z ≠ K.zero := fun h0 => h10 (by rw [← hN, h0, nrm_zero_succ])
  match LibBWNonzero.bW_nonzero K k hK h10 k' hk z hz e L hd hL with
  | ⟨θ, hθ, hn⟩ =>
    match hinv _ hn with
    | ⟨t, ht⟩ => exact ⟨_, t, ht, LibH90QuadFull.h90_of_theta K k hp hc z θ t (e + 1) hN (hfix θ hθ) ht⟩

end LibH90Full

#print axioms LibH90Full.nrm_zero_succ
#print axioms LibH90Full.h90_full
