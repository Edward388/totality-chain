/-
  lang/TiltSharpEq — the sharp map of the tilt is well defined and sends 1 to 1 (LGL P2d-3, K7c): equal tilt
  sequences (lang/Tilt.EqT, componentwise in O/l) have congruent sharp values modulo l^(k+1) (sharp_eqT, from
  lang/PowIterK.powK_lift_iter: x_k ≡ y_k modulo l gives x_k^(l^k) ≡ y_k^(l^k) modulo l^(k+1)), so x♯ does not depend
  on the representatives; and 1♯_k = 1 (sharp_one, lang/FrobMul.one_pow).
    sharp_eqT, sharp_one
  Lean 4 core plus lang/TiltSharp, lang/FrobMul; proofs by hand, no axioms.
-/
import lang.TiltSharp
import lang.FrobMul

namespace TiltSharpEq

open LibInt (intR)
open NumField (ZP)
open AlgClos (Tower EltK EqK powK)
open PowIterK (cast)
open TiltSharp (sharp)

/-- **equal tilt sequences have congruent sharp values (l = n + 1).** -/
theorem sharp_eqT (n : Nat) (T : Tower (n + 1)) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (x y : Nat → EltK T 1) (h : Tilt.EqT T x y) (k : Nat) : EqK T (k + 1) (sharp T x k) (sharp T y k) := by
  have h1 := PowIterK.powK_lift_iter n T hmon 0 k (cast T 1 (0 + k + 1) (x k)) (cast T 1 (0 + k + 1) (y k)) (h k)
  rw [TiltSharp.zero_add' k] at h1
  exact h1

/-- **1♯_k = 1.** -/
theorem sharp_one (l : Nat) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one]) (k : Nat) :
    EqK T (k + 1) (sharp T (Tilt.oneT T) k) (PushOne.oneK T (k + 1)) :=
  FrobMul.one_pow l T hmon (k + 1) (l ^ k)

end TiltSharpEq

#print axioms TiltSharpEq.sharp_eqT
#print axioms TiltSharpEq.sharp_one
