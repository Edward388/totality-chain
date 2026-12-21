/-
  lib/AddH90Fixed.lean — T46 shared library: additive Hilbert 90 inside F_(p^e) when p ∤ e (characteristic p):
    add_h90_fixed   Fix e a, s · e = 1, Tr_e(a) = 0 ⇒ ∃ c, Fix e c ∧ c^p − c = a
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TrcFix

namespace LibAddH90Fixed
open DetChain LibRing LibASFrob LibAddH90 LibFixSubring

variable {R : Type} (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
/-- **a ∈ F_(p^e) of trace 0 is c^p − c with c ∈ F_(p^e) (p ∤ e).** -/
theorem add_h90_fixed (a s : R) (e : Nat) (ha : Fix K k e a) (hs : K.mul s (castN K e) = K.one)
    (h0 : trc K k a e = K.zero) : ∃ c : R, Fix K k e c ∧ sub K (pw K c (k + 1)) c = a := by
  have hsp : pw K s (k + 1) = s :=
    LibFixPowInv.fix_inv K (k + 1) (castN K e) s (LibFrobCastZ.castN_frob K k hp hc e)
      (by rw [← hs]; generalize castN K e = u; lib_ring)
  have hsf : Fix K k e s := LibFrobOrbit.fix_iter K (k + 1) s hsp e
  have hS : LibConjSum.conjSum K k s e = K.one := by
    rw [← LibConjSum.trc_conjSum K k hp hc, LibTraceFixedFp.trc_fixed_elt K k hp hc s hsp e, ← hs]
    generalize castN K e = u; lib_ring
  exact ⟨K.neg (bA K k a s e), fix_neg K k hp hc e _ (LibTrcFix.bA_fix K k hp hc e a s ha hsf e),
    add_h90_as K k hp hc a s e h0 hS hsf⟩

end LibAddH90Fixed

#print axioms LibAddH90Fixed.add_h90_fixed
