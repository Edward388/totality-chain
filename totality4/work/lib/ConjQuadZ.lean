/-
  lib/ConjQuadZ.lean — T46 shared library: the conjugate polynomial of z = a + b r with a^p = a, b^p = b and
  r^p = −r (characteristic p, 1 ≠ 0):
    conj_quad_z   (x − z)(x − z^p) = x² − 2a x + (a² − b² r²), coefficient by coefficient
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormH90Quad

namespace LibConjQuadZ
open DetChain LibRing LibConjPoly

variable {R : Type} [DecidableEq R] (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
theorem conj_quad_z (h10 : K.one ≠ K.zero) (a b r : R) (ha : pw K a (k + 1) = a) (hb : pw K b (k + 1) = b)
    (hr : pw K r (k + 1) = K.neg r) :
    LibSylvRes.cf K (conjP K k (K.add a (K.mul b r)) 2).1 0 = K.add (K.mul a a) (K.neg (K.mul (K.mul b b) (K.mul r r))) ∧
    LibSylvRes.cf K (conjP K k (K.add a (K.mul b r)) 2).1 1 = K.neg (K.add a a) ∧
    LibSylvRes.cf K (conjP K k (K.add a (K.mul b r)) 2).1 2 = K.one := by
  have q := LibConjQuad.conj_quad K k hp hc h10 (K.add a (K.mul b r))
  refine ⟨?_, ?_, q.2.2.1⟩
  · rw [q.1, LibConjQuadTN.nrm2]; exact LibQuadConjZ.norm_z K k hp hc a b r ha hb hr
  · rw [q.2.1, LibConjQuadTN.trc2 K k hp hc, LibQuadConjZ.trace_z K k hp hc a b r ha hb hr]

end LibConjQuadZ

#print axioms LibConjQuadZ.conj_quad_z
