/-
  lib/InnerMul.lean — T46 shared library (G1368): the inner inequality is closed under pointwise products.

  Ordered commutative ring (YMChain.ORing). Inner u: u_x u_(x+t+t+w) ≤ u_(x+t) u_(x+t+w) (LibDPFin.Inner):
    inner_mul      u, v ≥ 0, Inner u, Inner v ⇒ Inner (u · v)     (no positivity, finite supports allowed)
    inner_lc       Inner u ⇒ u_k u_(k+2) ≤ u_(k+1)²
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DPFin

namespace LibInnerMul
open DetChain LibRing YMChain LibLCSpread LibPascalLC LibDPFin

variable {R : Type} (K : CRing R) (O : ORing K)

theorem inner_mul (u v : Nat → R) (hu : ∀ k, O.le K.zero (u k)) (hv : ∀ k, O.le K.zero (v k))
    (hiu : Inner K O u) (hiv : Inner K O v) : Inner K O (fun k => K.mul (u k) (v k)) := by
  intro x t w
  show O.le (K.mul (K.mul (u x) (v x)) (K.mul (u (x + t + t + w)) (v (x + t + t + w))))
    (K.mul (K.mul (u (x + t)) (v (x + t))) (K.mul (u (x + t + w)) (v (x + t + w))))
  have h := mul_le_mul2 K O _ _ _ _ (O.mul_nonneg _ _ (hu _) (hu _)) (hiu x t w) (O.mul_nonneg _ _ (hv _) (hv _)) (hiv x t w)
  exact congr_le K O (by lib_ring) (by lib_ring) h

theorem inner_lc (u : Nat → R) (hi : Inner K O u) (k : Nat) :
    O.le (K.mul (u k) (u (k + 2))) (K.mul (u (k + 1)) (u (k + 1))) := hi k 1 0

end LibInnerMul

#print axioms LibInnerMul.inner_mul
#print axioms LibInnerMul.inner_lc
