/-
  lib/TrcFix.lean — T46 shared library: the trace pieces and the additive Hilbert 90 witness stay in F_(p^e)
  (characteristic p; Fix e a means a^(p^e) = a, lib/FixSubring):
    fix_frob   Fix e a ⇒ Fix e (a^p)
    trc_fix    Fix e a ⇒ Fix e (Tr_j(a)) for every j
    bA_fix     Fix e a, Fix e θ ⇒ Fix e (bA a θ j) for every j
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AddH90Trace

namespace LibTrcFix
open DetChain LibRing LibASFrob LibAddH90 LibFixSubring

variable {R : Type} (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

theorem fix_frob (e : Nat) (a : R) (ha : Fix K k e a) (n : Nat) : Fix K k e (pw K a n) :=
  LibFixPowInv.fix_pow K _ a ha n

include hp hc in
theorem trc_fix (e : Nat) (a : R) (ha : Fix K k e a) : ∀ j, Fix K k e (trc K k a j)
  | 0 => fix_zero K k e
  | j + 1 => fix_add K k hp hc e _ _ ha (fix_frob K k e _ (trc_fix e a ha j) _)

include hp hc in
theorem bA_fix (e : Nat) (a θ : R) (ha : Fix K k e a) (hθ : Fix K k e θ) : ∀ j, Fix K k e (bA K k a θ j)
  | 0 => fix_zero K k e
  | j + 1 => fix_add K k hp hc e _ _ (bA_fix e a θ ha hθ j)
      (fix_mul K k e _ _ (trc_fix K k hp hc e a ha j) (fix_frob K k e θ hθ _))

end LibTrcFix

#print axioms LibTrcFix.fix_frob
#print axioms LibTrcFix.trc_fix
#print axioms LibTrcFix.bA_fix
