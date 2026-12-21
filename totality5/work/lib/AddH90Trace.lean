/-
  lib/AddH90Trace.lean — T46 shared library: additive Hilbert 90 from one element of invertible trace
  (characteristic p):
    add_h90_trace   θ^(p^e) = θ, Tr_e(θ) · v = 1, Tr_e(a) = 0 ⇒ ∃ c, c^p − c = a
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.H90QuadFull

namespace LibAddH90Trace
open DetChain LibRing LibASFrob LibAddH90

variable {R : Type} (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
theorem add_h90_trace (a θ v : R) (e : Nat) (hθ : pw K θ ((k + 1) ^ e) = θ) (hv : K.mul (trc K k θ e) v = K.one)
    (ha : trc K k a e = K.zero) : ∃ c : R, sub K (pw K c (k + 1)) c = a := by
  have hvp : pw K v (k + 1) = v :=
    LibFixPowInv.fix_inv K (k + 1) _ v (LibTraceFp.trc_fixed K k hp hc θ e hθ) hv
  have hS : LibConjSum.conjSum K k (K.mul v θ) e = K.one := by
    rw [← LibConjSum.trc_conjSum K k hp hc, LibTraceLinFp.trc_fixed_mul K k v hvp θ e, ← hv]
    generalize trc K k θ e = u; lib_ring
  have hθ' : pw K (K.mul v θ) ((k + 1) ^ e) = K.mul v θ := by
    rw [LibEuler.mul_pw_r, LibFrobOrbit.fix_iter K (k + 1) v hvp e, hθ]
  exact ⟨K.neg (bA K k a (K.mul v θ) e), add_h90_as K k hp hc a (K.mul v θ) e ha hS hθ'⟩

end LibAddH90Trace

#print axioms LibAddH90Trace.add_h90_trace
