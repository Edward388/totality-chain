/-
  lib/QuadNormTr.lean — T46 shared library: in F_p[√n] (lib/QuadFrob setting: p = 2m + 1, n^m = −1, a^p = a, b^p = b)
  the degree-2 norm and trace of lib/NormFp and lib/ASFrob are the explicit formulas:
    quad_nrm2    N_2(a, b) = z · z^p = emb (a² − n b²)
    quad_trc2    Tr_2(a, b) = z + z^p = emb (a + a)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QuadH90
import lib.FrobCastZ

namespace LibQuadNormTr
open DetChain LibRing LibQuadRing

variable {R : Type} (K : CRing R) (n : R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
theorem quad_nrm2 (m : Nat) (hk : k = 2 * m) (hn : pw K n m = K.neg K.one) (a b : R)
    (ha : pw K a (k + 1) = a) (hb : pw K b (k + 1) = b) :
    LibNormFp.nrmF (quad K n) k (a, b) (1 + 1) = emb K (qnorm K n (a, b)) := by
  show (quad K n).mul (a, b) (pw (quad K n) ((quad K n).mul (a, b) (pw (quad K n) (quad K n).one (k + 1))) (k + 1)) = _
  rw [LibNegOneSq.pw_one_n (quad K n) (k + 1),
    show (quad K n).mul (a, b) (quad K n).one = (a, b) by generalize ((a, b) : R × R) = u; lib_ring,
    LibQuadFrob.quad_frob_conj K n k hp hc m hk hn a b ha hb]
  exact mul_self_norm K n (a, b)

include hp hc in
theorem quad_trc2 (m : Nat) (hk : k = 2 * m) (hn : pw K n m = K.neg K.one) (a b : R)
    (ha : pw K a (k + 1) = a) (hb : pw K b (k + 1) = b) :
    LibASFrob.trc (quad K n) k (a, b) (1 + 1) = emb K (K.add a a) := by
  show (quad K n).add (a, b) (pw (quad K n) ((quad K n).add (a, b) (pw (quad K n) (quad K n).zero (k + 1))) (k + 1)) = _
  rw [LibFrobCastZ.pw_zero_succ (quad K n) k,
    show (quad K n).add (a, b) (quad K n).zero = (a, b) by generalize ((a, b) : R × R) = u; lib_ring,
    LibQuadFrob.quad_frob_conj K n k hp hc m hk hn a b ha hb]
  apply Prod.ext
  · rfl
  · show K.add b (K.neg b) = K.zero; lib_ring

end LibQuadNormTr

#print axioms LibQuadNormTr.quad_nrm2
#print axioms LibQuadNormTr.quad_trc2
