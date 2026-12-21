/-
  lib/TraceFrobInv.lean — T46 shared library: the trace is invariant under the Frobenius on elements of F_(p^e):
    trc_frob_inv   c^(p^e) = c ⇒ Tr_e(c^p) = Tr_e(c)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormFixedFp

namespace LibTraceFrobInv
open DetChain LibRing LibASFrob

variable {R : Type} (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
theorem trc_frob_inv (c : R) (e : Nat) (h : pw K c ((k + 1) ^ e) = c) : trc K k (pw K c (k + 1)) e = trc K k c e := by
  rw [← LibTraceFp.trc_frob K k hp hc c e]; exact LibTraceFp.trc_fixed K k hp hc c e h

end LibTraceFrobInv

#print axioms LibTraceFrobInv.trc_frob_inv
