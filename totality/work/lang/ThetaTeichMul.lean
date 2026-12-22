/-
  lang/ThetaTeichMul — theta is multiplicative on Teichmüller representatives and sends [1] to 1 (LGL P2d-3, K7c):
      theta_k([x y]) ≡ theta_k([x]) theta_k([y]),   theta_k([1]) ≡ 1   modulo l^(k+1)      (theta_teich_mul, theta_one),
  from lang/ThetaTeich.theta_teich, lang/TiltSharpMul.sharp_mul and lang/TiltSharpEq.sharp_one.
    theta_teich_mul, theta_one
  Lean 4 core plus lang/ThetaTeich, lang/TiltSharpMul, lang/TiltSharpEq; proofs by hand, no axioms.
-/
import lang.ThetaTeich
import lang.TiltSharpMul
import lang.TiltSharpEq

namespace ThetaTeichMul

open LibInt (intR)
open NumField (ZP)
open AlgClos (Tower EltK EqK addK mulK powK)
open PowIterK (cast)
open TiltSharp (sharp)
open PushZero (zeroK)

open ThetaCompat (thetaK)
open ThetaTeich (teich)

/-- **theta_k([x y]) ≡ theta_k([x]) theta_k([y]) (l = n + 1).** -/
theorem theta_teich_mul (n : Nat) (T : Tower (n + 1)) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one]) (x y : Nat → EltK T 1) (k : Nat) :
    EqK T (k + 1) (thetaK T (teich T (Tilt.mulT T x y)) k)
      (mulK T (k + 1) (thetaK T (teich T x) k) (thetaK T (teich T y) k)) := by
  have hl : 0 < n + 1 := Nat.succ_pos n
  exact PushTrans.eqK_trans (n + 1) hl T hmon (k + 1) _ _ _ (ThetaTeich.theta_teich n T hmon (Tilt.mulT T x y) k)
    (PushTrans.eqK_trans (n + 1) hl T hmon (k + 1) _ _ _ (TiltSharpMul.sharp_mul n T hmon x y k)
      (PushK2.mulK_eqK (n + 1) hl T hmon (k + 1) _ _ _ _
        (PushEq.eqK_symm (n + 1) hl T hmon (k + 1) _ _ (ThetaTeich.theta_teich n T hmon x k))
        (PushEq.eqK_symm (n + 1) hl T hmon (k + 1) _ _ (ThetaTeich.theta_teich n T hmon y k))))

/-- **theta_k([1]) ≡ 1.** -/
theorem theta_one (n : Nat) (T : Tower (n + 1)) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one]) (k : Nat) :
    EqK T (k + 1) (thetaK T (teich T (Tilt.oneT T)) k) (PushOne.oneK T (k + 1)) := by
  have hl : 0 < n + 1 := Nat.succ_pos n
  exact PushTrans.eqK_trans (n + 1) hl T hmon (k + 1) _ _ _ (ThetaTeich.theta_teich n T hmon (Tilt.oneT T) k)
    (TiltSharpEq.sharp_one (n + 1) T hmon k)

end ThetaTeichMul

#print axioms ThetaTeichMul.theta_teich_mul
#print axioms ThetaTeichMul.theta_one
