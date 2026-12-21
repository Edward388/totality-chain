/-
  lib/QuadConjZ.lean — T46 shared library: the Frobenius on F_p(r) with r^p = −r (a square root of a non-residue),
  in characteristic p. For a^p = a, b^p = b:
    conj_z    (a + b r)^p = a − b r
    norm_z    (a + b r)(a + b r)^p = a² − b² r²
    trace_z   (a + b r) + (a + b r)^p = 2 a
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NonresNoRoot

namespace LibQuadConjZ
open DetChain LibRing

variable {R : Type} (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
theorem conj_z (a b r : R) (ha : pw K a (k + 1) = a) (hb : pw K b (k + 1) = b) (hr : pw K r (k + 1) = K.neg r) :
    pw K (K.add a (K.mul b r)) (k + 1) = K.add a (K.neg (K.mul b r)) := by
  rw [LibFrob.frob_add K k hp hc, LibEuler.mul_pw_r, ha, hb, hr]; lib_ring

include hp hc in
theorem norm_z (a b r : R) (ha : pw K a (k + 1) = a) (hb : pw K b (k + 1) = b) (hr : pw K r (k + 1) = K.neg r) :
    K.mul (K.add a (K.mul b r)) (pw K (K.add a (K.mul b r)) (k + 1)) =
      K.add (K.mul a a) (K.neg (K.mul (K.mul b b) (K.mul r r))) := by
  rw [conj_z K k hp hc a b r ha hb hr]; lib_ring

include hp hc in
theorem trace_z (a b r : R) (ha : pw K a (k + 1) = a) (hb : pw K b (k + 1) = b) (hr : pw K r (k + 1) = K.neg r) :
    K.add (K.add a (K.mul b r)) (pw K (K.add a (K.mul b r)) (k + 1)) = K.add a a := by
  rw [conj_z K k hp hc a b r ha hb hr]; lib_ring

end LibQuadConjZ

#print axioms LibQuadConjZ.conj_z
#print axioms LibQuadConjZ.norm_z
#print axioms LibQuadConjZ.trace_z
