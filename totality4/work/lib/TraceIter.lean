/-
  lib/TraceIter.lean — T46 shared library: the trace over a multiple of the period, in characteristic p:
    trc_iter        c^(p^e) = c ⇒ Tr_(e·m)(c) = m · Tr_e(c)
    trc_iter_char   c^(p^e) = c ⇒ Tr_(e·p)(c) = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FrobIterInj

namespace LibTraceIter
open DetChain LibRing LibASFrob

variable {R : Type} (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
/-- **c^(p^e) = c ⇒ Tr_(e·m)(c) = m · Tr_e(c).** -/
theorem trc_iter (c : R) (e : Nat) (h : pw K c ((k + 1) ^ e) = c) :
    ∀ m, trc K k c (e * m) = K.mul (castN K m) (trc K k c e)
  | 0 => by show K.zero = K.mul K.zero (trc K k c e); generalize trc K k c e = u; lib_ring
  | m + 1 => by
    show trc K k c (e * m + e) = K.mul (K.add K.one (castN K m)) (trc K k c e)
    have hT := LibTraceFp.trc_fixed K k hp hc c e h
    have hx : pw K (K.mul (castN K m) (trc K k c e)) (k + 1) = K.mul (castN K m) (trc K k c e) := by
      rw [LibEuler.mul_pw_r, LibFrobCastZ.castN_frob K k hp hc, hT]
    rw [LibTraceTower.trc_tower K k hp hc c (e * m) e, trc_iter c e h m,
      LibFrobOrbit.fix_iter K (k + 1) _ hx e]
    generalize castN K m = u; generalize trc K k c e = v; lib_ring

include hp hc in
theorem trc_iter_char (c : R) (e : Nat) (h : pw K c ((k + 1) ^ e) = c) : trc K k c (e * (k + 1)) = K.zero := by
  rw [trc_iter K k hp hc c e h (k + 1), hc]; generalize trc K k c e = v; lib_ring

end LibTraceIter

#print axioms LibTraceIter.trc_iter
#print axioms LibTraceIter.trc_iter_char
