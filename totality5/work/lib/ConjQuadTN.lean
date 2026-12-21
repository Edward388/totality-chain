/-
  lib/ConjQuadTN.lean — T46 shared library: trace and norm in degree 2:
    trc2   Tr_2(c) = c + c^p      (characteristic p)
    nrm2   N_2(c) = c · c^p       (any commutative ring)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ConjQuad

namespace LibConjQuadTN
open DetChain LibRing LibASFrob LibNormFp

variable {R : Type} (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
theorem trc2 (c : R) : trc K k c 2 = K.add c (pw K c (k + 1)) := by
  rw [LibTraceFp.trc_succ' K k hp hc c 1, LibTraceFp.trc_succ' K k hp hc c 0]
  show K.add (K.add K.zero (pw K c 1)) (pw K c ((k + 1) ^ 0 * (k + 1))) = _
  rw [LibPtFrobRoot.pw_one, show (k + 1) ^ 0 * (k + 1) = k + 1 by lib_nat]
  generalize pw K c (k + 1) = u; lib_ring

theorem nrm2 (c : R) : nrmF K k c 2 = K.mul c (pw K c (k + 1)) := by
  rw [nrm_succ' K k c 1, nrm_succ' K k c 0]
  show K.mul (K.mul K.one (pw K c 1)) (pw K c ((k + 1) ^ 0 * (k + 1))) = _
  rw [LibPtFrobRoot.pw_one, show (k + 1) ^ 0 * (k + 1) = k + 1 by lib_nat]
  generalize pw K c (k + 1) = u; lib_ring

end LibConjQuadTN

#print axioms LibConjQuadTN.trc2
#print axioms LibConjQuadTN.nrm2
