/-
  lib/AddH90Coprime.lean — T46 shared library: additive Hilbert 90 when e is invertible (p ∤ e), in characteristic p:
    add_h90_coprime   s · e = 1, Tr_e(a) = 0 ⇒ ∃ c, c^p − c = a        (θ = s = 1/e in the witness of lib/AddH90)
    add_h90_back      c^(p^e) = c ⇒ Tr_e(c^p − c) = 0                  (the converse, lib/TraceAS)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AddH90

namespace LibAddH90Coprime
open DetChain LibRing LibASFrob LibConjSum LibAddH90

variable {R : Type} (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
/-- **Tr_e(a) = 0 and e invertible ⇒ a = c^p − c.** -/
theorem add_h90_coprime (a s : R) (e : Nat) (hs : K.mul s (castN K e) = K.one) (ha : trc K k a e = K.zero) :
    ∃ c : R, sub K (pw K c (k + 1)) c = a := by
  have hsp : pw K s (k + 1) = s :=
    LibFixPowInv.fix_inv K (k + 1) (castN K e) s (LibFrobCastZ.castN_frob K k hp hc e)
      (by rw [← hs]; generalize castN K e = u; lib_ring)
  have hS : conjSum K k s e = K.one := by
    rw [← LibConjSum.trc_conjSum K k hp hc, LibTraceFixedFp.trc_fixed_elt K k hp hc s hsp e, ← hs]
    generalize castN K e = u; lib_ring
  exact ⟨K.neg (bA K k a s e),
    add_h90_as K k hp hc a s e ha hS (LibFrobOrbit.fix_iter K (k + 1) s hsp e)⟩

include hp hc in
theorem add_h90_back (c : R) (e : Nat) (h : pw K c ((k + 1) ^ e) = c) :
    trc K k (sub K (pw K c (k + 1)) c) e = K.zero :=
  LibTraceAS.trc_as_zero K k hp hc c e h

end LibAddH90Coprime

#print axioms LibAddH90Coprime.add_h90_coprime
#print axioms LibAddH90Coprime.add_h90_back
