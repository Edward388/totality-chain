/-
  lib/TraceFp.lean — T46 shared library: the trace c + c^p + … + c^(p^(e−1)) (LibASFrob.trc) in characteristic p.
    trc_succ'     trc c (e+1) = trc c e + c^(p^e)
    trc_add       additive
    trc_frob      (trc c e)^p = trc (c^p) e
    trc_fixed     c^(p^e) = c ⇒ (trc c e)^p = trc c e     (the trace lies in the prime field)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LinFrobP
import lib.ASFrob

namespace LibTraceFp
open DetChain LibRing LibASFrob

variable {R : Type} (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
/-- **Additivity of the trace.** -/
theorem trc_add (a b : R) : ∀ e, trc K k (K.add a b) e = K.add (trc K k a e) (trc K k b e)
  | 0 => by show K.zero = K.add K.zero K.zero; lib_ring
  | e + 1 => by
    show K.add (K.add a b) (pw K (trc K k (K.add a b) e) (k + 1)) =
      K.add (K.add a (pw K (trc K k a e) (k + 1))) (K.add b (pw K (trc K k b e) (k + 1)))
    rw [trc_add a b e, LibFrob.frob_add K k hp hc]
    generalize pw K (trc K k a e) (k + 1) = u; generalize pw K (trc K k b e) (k + 1) = v; lib_ring

include hp hc in
/-- (trc c e)^p = trc (c^p) e. -/
theorem trc_frob (c : R) : ∀ e, pw K (trc K k c e) (k + 1) = trc K k (pw K c (k + 1)) e
  | 0 => LibPtFrob.fr_zero K k
  | e + 1 => by
    show pw K (K.add c (pw K (trc K k c e) (k + 1))) (k + 1) =
      K.add (pw K c (k + 1)) (pw K (trc K k (pw K c (k + 1)) e) (k + 1))
    rw [LibFrob.frob_add K k hp hc, trc_frob c e]

include hp hc in
/-- trc c (e+1) = trc c e + c^(p^e). -/
theorem trc_succ' (c : R) : ∀ e, trc K k c (e + 1) = K.add (trc K k c e) (pw K c ((k + 1) ^ e))
  | 0 => by
    show K.add c (pw K K.zero (k + 1)) = K.add K.zero (pw K c 1)
    rw [LibPtFrobRoot.pw_one, show pw K K.zero (k + 1) = K.zero from LibPtFrob.fr_zero K k]; lib_ring
  | e + 1 => by
    show K.add c (pw K (trc K k c (e + 1)) (k + 1)) =
      K.add (K.add c (pw K (trc K k c e) (k + 1))) (pw K c ((k + 1) ^ (e + 1)))
    rw [trc_succ' c e, LibFrob.frob_add K k hp hc,
      show (k + 1) ^ (e + 1) = (k + 1) ^ e * (k + 1) from rfl, LibEuler.pw_mul_r]
    generalize pw K (trc K k c e) (k + 1) = u; generalize pw K (pw K c ((k + 1) ^ e)) (k + 1) = v; lib_ring

include hp hc in
/-- **c^(p^e) = c ⇒ the trace is fixed by the Frobenius.** -/
theorem trc_fixed (c : R) (e : Nat) (h : pw K c ((k + 1) ^ e) = c) : pw K (trc K k c e) (k + 1) = trc K k c e := by
  have h1 := trc_succ' K k hp hc c e
  rw [h] at h1
  have h2 : trc K k c (e + 1) = K.add c (pw K (trc K k c e) (k + 1)) := rfl
  have e3 : pw K (trc K k c e) (k + 1) = K.add (K.neg c) (K.add c (pw K (trc K k c e) (k + 1))) := by
    generalize pw K (trc K k c e) (k + 1) = u; lib_ring
  rw [e3, ← h2, h1]; generalize trc K k c e = u; lib_ring

end LibTraceFp

#print axioms LibTraceFp.trc_add
#print axioms LibTraceFp.trc_frob
#print axioms LibTraceFp.trc_succ'
#print axioms LibTraceFp.trc_fixed
