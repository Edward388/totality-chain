/-
  lib/ConjInv.lean — T46 shared library: trace and norm are the same on all Frobenius conjugates, in characteristic p:
    trc_conj   c^(p^e) = c ⇒ Tr_e(c^(p^j)) = Tr_e(c)
    nrm_conj   no zero divisors, c^(p^e) = c ⇒ N_e(c^(p^j)) = N_e(c)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FixPowInv

namespace LibConjInv
open DetChain LibRing LibASFrob LibNormFp

variable {R : Type} (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
theorem trc_conj (c : R) (e : Nat) (h : pw K c ((k + 1) ^ e) = c) :
    ∀ j, trc K k (pw K c ((k + 1) ^ j)) e = trc K k c e
  | 0 => by rw [show (k + 1) ^ 0 = 1 from rfl, LibPtFrobRoot.pw_one]
  | j + 1 => by
    rw [show (k + 1) ^ (j + 1) = (k + 1) ^ j * (k + 1) from rfl, LibEuler.pw_mul_r,
      LibTraceFrobInv.trc_frob_inv K k hp hc _ e (LibFixPowInv.fix_pow K _ c h _), trc_conj c e h j]

theorem nrm_conj (hK : NoZD K) (c : R) (e : Nat) (h : pw K c ((k + 1) ^ e) = c) :
    ∀ j, nrmF K k (pw K c ((k + 1) ^ j)) e = nrmF K k c e
  | 0 => by rw [show (k + 1) ^ 0 = 1 from rfl, LibPtFrobRoot.pw_one]
  | j + 1 => by
    rw [show (k + 1) ^ (j + 1) = (k + 1) ^ j * (k + 1) from rfl, LibEuler.pw_mul_r,
      LibNormFrobInv.nrm_frob_inv K k hK _ e (LibFixPowInv.fix_pow K _ c h _), nrm_conj hK c e h j]

end LibConjInv

#print axioms LibConjInv.trc_conj
#print axioms LibConjInv.nrm_conj
