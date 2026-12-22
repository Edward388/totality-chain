/-
  lang/ThetaEqT — theta is well defined on classes of the tilt (LGL P2d-3, K7c): if a_i and b_i are equal tilt
  sequences (lang/Tilt.EqT) for every i, then theta_k(a) ≡ theta_k(b) modulo l^(k+1) (theta_eqT: termwise by
  lang/ShiftNEq.shiftN_eqT and lang/TiltSharpEq.sharp_eqT, then lang/ThetaSum.sumK_eqK).
    term_eqT, theta_eqT
  Lean 4 core plus lang/ThetaCompat, lang/ShiftNEq, lang/TiltSharpEq; proofs by hand, no axioms.
-/
import lang.ThetaCompat
import lang.ShiftNEq
import lang.TiltSharpEq

namespace ThetaEqT

open LibInt (intR)
open NumField (ZP)
open AlgClos (Tower EltK EqK addK mulK powK)
open PowIterK (cast)
open TiltSharp (sharp)

open ThetaCompat (termF thetaK)

/-- **equal components give congruent terms (l = n + 1).** -/
theorem term_eqT (n : Nat) (T : Tower (n + 1)) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one]) (a b : Nat → Nat → EltK T 1)
    (h : ∀ i, Tilt.EqT T (a i) (b i)) (k i : Nat) : EqK T (k + 1) (termF T a k i) (termF T b k i) :=
  PushK2.mulK_eqK_r (n + 1) (Nat.succ_pos n) T hmon (k + 1) _ _ _
    (TiltSharpEq.sharp_eqT n T hmon _ _ (ShiftNEq.shiftN_eqT T (a i) (b i) (h i) i) k)

/-- **theta_k(a) ≡ theta_k(b) when a_i = b_i in the tilt for every i.** -/
theorem theta_eqT (n : Nat) (T : Tower (n + 1)) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one]) (a b : Nat → Nat → EltK T 1)
    (h : ∀ i, Tilt.EqT T (a i) (b i)) (k : Nat) : EqK T (k + 1) (thetaK T a k) (thetaK T b k) :=
  ThetaSum.sumK_eqK (n + 1) (Nat.succ_pos n) T hmon (k + 1) _ _ (term_eqT n T hmon a b h k) (k + 1)

end ThetaEqT

#print axioms ThetaEqT.term_eqT
#print axioms ThetaEqT.theta_eqT
