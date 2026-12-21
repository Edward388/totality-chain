/-
  lib/NormH90Quad.lean — T46 shared library: Hilbert 90 in degree 2 with an explicit witness (characteristic p).
  For z^(p²) = z and N(z) = z · z^p = 1, put w = 1 + z^p:
    h90_quad      z · w = w^p                 (so z = w^p / w whenever w is invertible)
    h90_quad_zero w = 0 ⇒ z = −1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormMulQ

namespace LibNormH90Quad
open DetChain LibRing LibNormMulQ

variable {R : Type} (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
/-- **N(z) = 1 ⇒ z (1 + z^p) = (1 + z^p)^p.** -/
theorem h90_quad (z : R) (h2 : pw K (pw K z (k + 1)) (k + 1) = z) (hN : nq K k z = K.one) :
    K.mul z (K.add K.one (pw K z (k + 1))) = pw K (K.add K.one (pw K z (k + 1))) (k + 1) := by
  rw [LibFrob.frob_add K k hp hc, LibNegOneSq.pw_one_n, h2]
  have e : K.mul z (K.add K.one (pw K z (k + 1))) = K.add z (nq K k z) := by
    show _ = K.add z (K.mul z (pw K z (k + 1))); generalize pw K z (k + 1) = u; lib_ring
  rw [e, hN]; lib_ring

/-- **w = 1 + z^p = 0 with N(z) = 1 forces z = −1.** -/
theorem h90_quad_zero (z : R) (hN : nq K k z = K.one) (hw : K.add K.one (pw K z (k + 1)) = K.zero) :
    z = K.neg K.one := by
  have hzp : pw K z (k + 1) = K.neg K.one := by
    calc pw K z (k + 1) = K.add (K.add K.one (pw K z (k + 1))) (K.neg K.one) := by
          generalize pw K z (k + 1) = u; lib_ring
      _ = K.neg K.one := by rw [hw]; lib_ring
  have h1 : K.mul z (K.neg K.one) = K.one := by rw [← hzp]; exact hN
  calc z = K.neg (K.mul z (K.neg K.one)) := by lib_ring
    _ = K.neg K.one := by rw [h1]

end LibNormH90Quad

#print axioms LibNormH90Quad.h90_quad
#print axioms LibNormH90Quad.h90_quad_zero
