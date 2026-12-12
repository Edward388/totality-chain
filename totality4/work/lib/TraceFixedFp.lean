/-
  lib/TraceFixedFp.lean — T46 shared library: the trace of a Frobenius-fixed element, in characteristic p:
    trc_fixed_elt   s^p = s ⇒ Tr_e(s) = e · s
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TraceAS

namespace LibTraceFixedFp
open DetChain LibRing LibASFrob

variable {R : Type} (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
/-- **s^p = s ⇒ Tr_e(s) = e · s.** -/
theorem trc_fixed_elt (s : R) (hs : pw K s (k + 1) = s) : ∀ e, trc K k s e = K.mul (castN K e) s
  | 0 => by show K.zero = K.mul K.zero s; lib_ring
  | e + 1 => by
    show K.add s (pw K (trc K k s e) (k + 1)) = K.mul (castN K (e + 1)) s
    rw [LibTraceFp.trc_frob K k hp hc s e, hs, trc_fixed_elt s hs e]
    show K.add s (K.mul (castN K e) s) = K.mul (K.add K.one (castN K e)) s
    generalize castN K e = u; lib_ring

end LibTraceFixedFp

#print axioms LibTraceFixedFp.trc_fixed_elt
