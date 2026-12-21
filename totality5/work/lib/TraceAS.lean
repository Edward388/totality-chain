/-
  lib/TraceAS.lean — T46 shared library: the trace of an Artin–Schreier difference telescopes, in characteristic p:
    trc_as       Tr_e(a^p − a) = a^(p^e) − a
    trc_as_zero  a^(p^e) = a ⇒ Tr_e(a^p − a) = 0       (the easy half of additive Hilbert 90)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormTower

namespace LibTraceAS
open DetChain LibRing LibASFrob

variable {R : Type} (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
/-- **Tr_e(a^p − a) = a^(p^e) − a.** -/
theorem trc_as (a : R) : ∀ e, trc K k (sub K (pw K a (k + 1)) a) e = sub K (pw K a ((k + 1) ^ e)) a
  | 0 => by
    show K.zero = K.add (pw K a 1) (K.neg a)
    rw [LibPtFrobRoot.pw_one]; lib_ring
  | e + 1 => by
    show K.add (sub K (pw K a (k + 1)) a) (pw K (trc K k (sub K (pw K a (k + 1)) a) e) (k + 1)) =
      sub K (pw K a ((k + 1) ^ (e + 1))) a
    rw [trc_as a e, LibPtFrobInj.frob_sub K k hp hc, show (k + 1) ^ (e + 1) = (k + 1) ^ e * (k + 1) from rfl,
      LibEuler.pw_mul_r]
    show K.add (K.add (pw K a (k + 1)) (K.neg a)) (K.add (pw K (pw K a ((k + 1) ^ e)) (k + 1)) (K.neg (pw K a (k + 1))))
      = K.add (pw K (pw K a ((k + 1) ^ e)) (k + 1)) (K.neg a)
    generalize pw K a (k + 1) = u; generalize pw K (pw K a ((k + 1) ^ e)) (k + 1) = v; lib_ring

include hp hc in
theorem trc_as_zero (a : R) (e : Nat) (h : pw K a ((k + 1) ^ e) = a) : trc K k (sub K (pw K a (k + 1)) a) e = K.zero := by
  rw [trc_as K k hp hc a e, h]; show K.add a (K.neg a) = K.zero; lib_ring

end LibTraceAS

#print axioms LibTraceAS.trc_as
#print axioms LibTraceAS.trc_as_zero
