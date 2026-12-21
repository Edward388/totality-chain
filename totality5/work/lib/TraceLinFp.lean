/-
  lib/TraceLinFp.lean — T46 shared library: the trace (LibASFrob.trc) is linear over Frobenius-fixed scalars:
    trc_fixed_mul   s^p = s ⇒ Tr(s a) = s Tr(a)
    trc_castN_mul   Tr(i a) = i Tr(a)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TraceCastFp

namespace LibTraceLinFp
open DetChain LibRing LibASFrob

variable {R : Type} (K : CRing R) (k : Nat)

theorem trc_fixed_mul (s : R) (hs : pw K s (k + 1) = s) (a : R) : ∀ e, trc K k (K.mul s a) e = K.mul s (trc K k a e)
  | 0 => by show K.zero = K.mul s K.zero; lib_ring
  | e + 1 => by
    show K.add (K.mul s a) (pw K (trc K k (K.mul s a) e) (k + 1)) = K.mul s (K.add a (pw K (trc K k a e) (k + 1)))
    rw [trc_fixed_mul s hs a e, LibEuler.mul_pw_r, hs]
    generalize pw K (trc K k a e) (k + 1) = u; lib_ring

theorem trc_castN_mul (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero) (i : Nat) (a : R) (e : Nat) :
    trc K k (K.mul (castN K i) a) e = K.mul (castN K i) (trc K k a e) :=
  trc_fixed_mul K k (castN K i) (LibFrobCastZ.castN_frob K k hp hc i) a e

end LibTraceLinFp

#print axioms LibTraceLinFp.trc_fixed_mul
#print axioms LibTraceLinFp.trc_castN_mul
