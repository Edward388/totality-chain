/-
  lib/QuadDisc.lean — T46 shared library: the discriminant of the quadratic conjugate polynomial:
    quad_disc   Tr_2(c)² − 4 N_2(c) = (c − c^p)²     (characteristic p)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ConjQuadTN

namespace LibQuadDisc
open DetChain LibRing LibASFrob LibNormFp

variable {R : Type} (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
theorem quad_disc (c : R) :
    K.add (K.mul (trc K k c 2) (trc K k c 2)) (K.neg (K.mul (castN K 4) (nrmF K k c 2))) =
      K.mul (K.add c (K.neg (pw K c (k + 1)))) (K.add c (K.neg (pw K c (k + 1)))) := by
  rw [LibConjQuadTN.trc2 K k hp hc, LibConjQuadTN.nrm2]
  show K.add _ (K.neg (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))) _)) = _
  generalize pw K c (k + 1) = u; lib_ring

end LibQuadDisc

#print axioms LibQuadDisc.quad_disc
