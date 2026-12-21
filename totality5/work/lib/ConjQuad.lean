/-
  lib/ConjQuad.lean — T46 shared library: the quadratic conjugate polynomial (characteristic p, 1 ≠ 0):
    P_c = (x − c)(x − c^p) = x² − Tr_2(c) x + N_2(c), coefficient by coefficient, zero above degree 2.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ConjVieta

namespace LibConjQuad
open DetChain LibRing LibConjPoly LibASFrob LibNormFp

variable {R : Type} [DecidableEq R] (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
/-- **(x − c)(x − c^p) = x² − Tr(c) x + N(c).** -/
theorem conj_quad (h10 : K.one ≠ K.zero) (c : R) :
    LibSylvRes.cf K (conjP K k c 2).1 0 = nrmF K k c 2 ∧
    LibSylvRes.cf K (conjP K k c 2).1 1 = K.neg (trc K k c 2) ∧
    LibSylvRes.cf K (conjP K k c 2).1 2 = K.one ∧
    ∀ j, 2 < j → LibSylvRes.cf K (conjP K k c 2).1 j = K.zero := by
  refine ⟨?_, LibConjVieta.conj_next K k hp hc h10 c 1, (monic_conjP K k h10 c 2).1, (monic_conjP K k h10 c 2).2⟩
  rw [LibConjVieta.conj_const]
  show K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (nrmF K k c 2) = nrmF K k c 2
  generalize nrmF K k c 2 = u; lib_ring

end LibConjQuad

#print axioms LibConjQuad.conj_quad
