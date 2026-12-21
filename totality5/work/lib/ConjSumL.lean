/-
  lib/ConjSumL.lean — T46 shared library: the sum and signed product of the conjugate list are the trace and norm:
    sumL_conjL       Σ (conjL c e) = Tr_e(c)            (characteristic p)
    negProd_conjL    Π (−conjL c e) = (−1)^e N_e(c)     (any commutative ring)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ConjDvd

namespace LibConjSumL
open DetChain LibRing LibPtFrob LibConjList LibPtVieta LibASFrob LibNormFp

variable {R : Type} [DecidableEq R] (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

omit [DecidableEq R] in
include hp hc in
theorem sumL_conjL : ∀ (e : Nat) (c : R), sumL K (conjL K k c e) = trc K k c e
  | 0, _ => rfl
  | e + 1, c => by
    show K.add c (sumL K (conjL K k (fr K k c) e)) = K.add c (pw K (trc K k c e) (k + 1))
    rw [sumL_conjL e (fr K k c), LibTraceFp.trc_frob K k hp hc c e]; rfl

omit [DecidableEq R] in
theorem negProd_conjL : ∀ (e : Nat) (c : R), negProd K (conjL K k c e) = K.mul (pw K (K.neg K.one) e) (nrmF K k c e)
  | 0, _ => by show K.one = K.mul K.one K.one; lib_ring
  | e + 1, c => by
    show K.mul (K.neg c) (negProd K (conjL K k (fr K k c) e)) =
      K.mul (K.mul (pw K (K.neg K.one) e) (K.neg K.one)) (K.mul c (pw K (nrmF K k c e) (k + 1)))
    rw [negProd_conjL e (fr K k c), LibNormFrobInv.nrm_frob K k c e]
    show K.mul (K.neg c) (K.mul (pw K (K.neg K.one) e) (nrmF K k (fr K k c) e)) =
      K.mul (K.mul (pw K (K.neg K.one) e) (K.neg K.one)) (K.mul c (nrmF K k (fr K k c) e))
    generalize pw K (K.neg K.one) e = u; generalize nrmF K k (fr K k c) e = v; lib_ring

end LibConjSumL

#print axioms LibConjSumL.sumL_conjL
#print axioms LibConjSumL.negProd_conjL
