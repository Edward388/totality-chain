/-
  lib/ConjSum.lean — T46 shared library: trace and norm as the sum and product of the Frobenius conjugates:
    conjSum c e = Σ_(j<e) c^(p^j),   conjProd c e = Π_(j<e) c^(p^j)
    trc_conjSum    Tr_e(c) = conjSum c e        (characteristic p)
    nrm_conjProd   N_e(c) = conjProd c e        (any commutative ring)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ConjInv

namespace LibConjSum
open DetChain LibRing LibASFrob LibNormFp

variable {R : Type} (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

def conjSum (c : R) : Nat → R
  | 0 => K.zero
  | e + 1 => K.add (conjSum c e) (pw K c ((k + 1) ^ e))

def conjProd (c : R) : Nat → R
  | 0 => K.one
  | e + 1 => K.mul (conjProd c e) (pw K c ((k + 1) ^ e))

include hp hc in
theorem trc_conjSum (c : R) : ∀ e, trc K k c e = conjSum K k c e
  | 0 => rfl
  | e + 1 => by
    rw [LibTraceFp.trc_succ' K k hp hc c e, trc_conjSum c e]; rfl

theorem nrm_conjProd (c : R) : ∀ e, nrmF K k c e = conjProd K k c e
  | 0 => rfl
  | e + 1 => by
    rw [nrm_succ' K k c e, nrm_conjProd c e]; rfl

end LibConjSum

#print axioms LibConjSum.trc_conjSum
#print axioms LibConjSum.nrm_conjProd
