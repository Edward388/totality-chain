/-
  lib/ConjVieta.lean — T46 shared library: the outer Vieta coefficients of the conjugate polynomial
  P_c = Π_(j<e) (x − c^(p^j)) are given by the norm and the trace:
    conj_const   constant term of P_c = (−1)^e N_e(c)
    conj_next    coefficient of x^e in P_c (degree e+1) = −Tr_(e+1)(c)       (characteristic p, 1 ≠ 0)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ConjSumL

namespace LibConjVieta
open DetChain LibRing LibPtFrob LibConjList LibConjPoly LibPtVieta LibASFrob LibNormFp

variable {R : Type} [DecidableEq R] (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

/-- **Constant term of P_c is (−1)^e N_e(c).** -/
theorem conj_const (c : R) (e : Nat) :
    LibSylvRes.cf K (conjP K k c e).1 0 = K.mul (pw K (K.neg K.one) e) (nrmF K k c e) := by
  show LibSylvRes.cf K (LibPtRoots.prodLin K (conjL K k c e)).1 0 = _
  rw [vieta_const, LibConjSumL.negProd_conjL]

include hp hc in
/-- **The next-to-top coefficient of P_c is −Tr(c).** -/
theorem conj_next (h10 : K.one ≠ K.zero) (c : R) (e : Nat) :
    LibSylvRes.cf K (conjP K k c (e + 1)).1 e = K.neg (trc K k c (e + 1)) := by
  have h := vieta_sum K h10 c (conjL K k (fr K k c) e)
  rw [len_conjL] at h
  show LibSylvRes.cf K (LibPtRoots.prodLin K (c :: conjL K k (fr K k c) e)).1 e = _
  rw [h]
  show K.neg (sumL K (conjL K k c (e + 1))) = _
  rw [LibConjSumL.sumL_conjL K k hp hc]

end LibConjVieta

#print axioms LibConjVieta.conj_const
#print axioms LibConjVieta.conj_next
