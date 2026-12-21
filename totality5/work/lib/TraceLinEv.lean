/-
  lib/TraceLinEv.lean — T46 shared library: the trace is the value of the additive polynomial x + x^p + … + x^(p^(e−1)):
    ones e        the coefficient list [1, …, 1] of length e
    trc_linEv     Tr_e(c) = L_(ones e)(c)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormFrobInv

namespace LibTraceLinEv
open DetChain LibRing LibASFrob LibLinPolyP

variable {R : Type} (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

def ones : Nat → List R
  | 0 => []
  | e + 1 => K.one :: ones e

include hp hc in
/-- **Tr_e(c) = c + c^p + … + c^(p^(e−1)) as an additive polynomial value.** -/
theorem trc_linEv : ∀ (e : Nat) (c : R), trc K k c e = linEv K k (ones K e) c
  | 0, _ => rfl
  | e + 1, c => by
    show K.add c (pw K (trc K k c e) (k + 1)) = K.add (K.mul K.one c) (linEv K k (ones K e) (pw K c (k + 1)))
    rw [← trc_linEv e (pw K c (k + 1)), ← LibTraceFp.trc_frob K k hp hc c e]
    generalize pw K (trc K k c e) (k + 1) = u; lib_ring

end LibTraceLinEv

#print axioms LibTraceLinEv.trc_linEv
