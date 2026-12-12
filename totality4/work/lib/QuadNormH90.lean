/-
  lib/QuadNormH90.lean — T46 shared library: Hilbert 90 in F_p[√n] with the explicit norm and trace
  (R = F_p: every element fixed by the Frobenius, nonzero elements invertible, p = 2m + 1, m > 0, n^m = −1):
    qnorm_h90    a² − n b² = 1 ⇒ ∃ s t, s t = 1 ∧ (a, b) = s · t^p          (so (a, b) = σ(t)/t)
    imag_as      (0, b) = c^p − c for some c ∈ F_p[√n]
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QuadNormTr

namespace LibQuadNormH90
open DetChain LibRing LibQuadRing

variable {R : Type} [DecidableEq R] (K : CRing R) (n : R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
theorem qnorm_h90 (hK : NoZD K) (h10 : K.one ≠ K.zero) (h2 : K.one ≠ K.neg K.one)
    (hinv : ∀ x : R, x ≠ K.zero → ∃ y, K.mul x y = K.one) (m : Nat) (hm : 0 < m) (hk : k = 2 * m)
    (hall : ∀ x : R, pw K x (k + 1) = x) (hn : pw K n m = K.neg K.one) (a b : R)
    (h1 : qnorm K n (a, b) = K.one) :
    ∃ s t : R × R, (quad K n).mul s t = (quad K n).one ∧ ((a, b) : R × R) = (quad K n).mul s (pw (quad K n) t (k + 1)) :=
  LibQuadH90.quad_h90 K n k hp hc hK h10 h2 hinv m hm hk hall hn (a, b)
    (by rw [LibQuadNormTr.quad_nrm2 K n k hp hc m hk hn a b (hall a) (hall b), h1]; rfl)

include hp hc in
theorem imag_as (hK : NoZD K) (h10 : K.one ≠ K.zero) (h2 : K.one ≠ K.neg K.one)
    (hinv : ∀ x : R, x ≠ K.zero → ∃ y, K.mul x y = K.one) (m : Nat) (hm : 0 < m) (hk : k = 2 * m)
    (hall : ∀ x : R, pw K x (k + 1) = x) (hn : pw K n m = K.neg K.one) (b : R) :
    ∃ c : R × R, sub (quad K n) (pw (quad K n) c (k + 1)) c = (K.zero, b) :=
  LibQuadH90.quad_add_h90 K n k hp hc hK h10 h2 hinv m hm hk hall hn (K.zero, b)
    (by rw [LibQuadNormTr.quad_trc2 K n k hp hc m hk hn K.zero b (hall _) (hall b),
          show K.add K.zero K.zero = K.zero by lib_ring]; rfl)

end LibQuadNormH90

#print axioms LibQuadNormH90.qnorm_h90
#print axioms LibQuadNormH90.imag_as
