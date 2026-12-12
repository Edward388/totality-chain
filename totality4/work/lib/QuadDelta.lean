/-
  lib/QuadDelta.lean — T46 shared library: for c with c^(p²) = c, δ = c − c^p is negated by the Frobenius and the
  discriminant D = δ² lies in the prime field (characteristic p):
    delta_frob   δ^p = −δ
    disc_frob    (δ²)^p = δ²
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QuadDisc

namespace LibQuadDelta
open DetChain LibRing

variable {R : Type} (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
theorem delta_frob (c : R) (h : pw K (pw K c (k + 1)) (k + 1) = c) :
    pw K (sub K c (pw K c (k + 1))) (k + 1) = K.neg (sub K c (pw K c (k + 1))) := by
  rw [LibPtFrobInj.frob_sub K k hp hc, h]
  show K.add (pw K c (k + 1)) (K.neg c) = K.neg (K.add c (K.neg (pw K c (k + 1))))
  generalize pw K c (k + 1) = u; lib_ring

include hp hc in
theorem disc_frob (c : R) (h : pw K (pw K c (k + 1)) (k + 1) = c) :
    pw K (K.mul (sub K c (pw K c (k + 1))) (sub K c (pw K c (k + 1)))) (k + 1) =
      K.mul (sub K c (pw K c (k + 1))) (sub K c (pw K c (k + 1))) := by
  rw [LibEuler.mul_pw_r, delta_frob K k hp hc c h]
  generalize sub K c (pw K c (k + 1)) = u; lib_ring

end LibQuadDelta

#print axioms LibQuadDelta.delta_frob
#print axioms LibQuadDelta.disc_frob
