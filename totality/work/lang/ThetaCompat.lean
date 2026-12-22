/-
  lang/ThetaCompat — the map theta on truncated Witt-type data of the tilt is compatible with reduction (LGL P2d-3,
  K7c; theta: W(O♭) → O_(C_l), the first map of Fontaine's B_dR): for tilt sequences a_0, a_1, …,
      theta_k(a) = Σ_(i ≤ k) l^i (a_i^(1/l^i))♯_k   in O/l^(k+1)                                (termF, thetaK),
  and theta_(k+1)(a) reduced modulo l^(k+1) is theta_k(a) (theta_compat): reduction commutes with the sum
  (lang/ThetaSum.red_sum), the new term l^(k+1)(…) vanishes modulo l^(k+1) (lang/ConstK.const_kill), and each old
  term moves by lang/TiltSharp.sharp_compat for the tilt sequence a_i^(1/l^i) (lang/TiltShiftN.tilt_shiftN). So
  (theta_k(a))_k is an element of lim O/l^(k+1) = O_(C_l).
    termF, thetaK, theta_compat
  Lean 4 core plus lang/ConstK, lang/ThetaSum, lang/TiltShiftN; proofs by hand, no axioms.
-/
import lang.ConstK
import lang.ThetaSum
import lang.TiltShiftN

namespace ThetaCompat

open LibInt (intR)
open NumField (ZP)
open AlgClos (Tower EltK EqK addK mulK)
open TiltSharp (sharp)
open ConstK (cK)
open ThetaSum (sumK)

/-- the term l^i (a_i^(1/l^i))♯_k. -/
def termF {l : Nat} (T : Tower l) (a : Nat → Nat → EltK T 1) (k i : Nat) : EltK T (k + 1) :=
  mulK T (k + 1) (cK T (k + 1) (Int.ofNat (l ^ i))) (sharp T (TiltShiftN.shiftN T i (a i)) k)

/-- theta_k(a) = Σ_(i ≤ k) l^i (a_i^(1/l^i))♯_k. -/
def thetaK {l : Nat} (T : Tower l) (a : Nat → Nat → EltK T 1) (k : Nat) : EltK T (k + 1) :=
  sumK T (k + 1) (termF T a k) (k + 1)

/-- **theta_(k+1)(a) ≡ theta_k(a) modulo l^(k+1) (l = n + 1).** -/
theorem theta_compat (n : Nat) (T : Tower (n + 1)) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one]) (a : Nat → Nat → EltK T 1)
    (ha : ∀ i, Tilt.IsTilt T (a i)) (k : Nat) :
    EqK T (k + 1) (RedK.red T (k + 1) 1 (thetaK T a (k + 1))) (thetaK T a k) := by
  have hl : 0 < n + 1 := Nat.succ_pos n
  have r1 := RedK.red_add (n + 1) hl T hmon (k + 1) 1 (sumK T (k + 1 + 1) (termF T a (k + 1)) (k + 1))
    (termF T a (k + 1) (k + 1))
  have r2 := ThetaSum.red_sum (n + 1) hl T hmon (k + 1) 1 (termF T a (k + 1)) (k + 1)
  have r3 : EqK T (k + 1) (RedK.red T (k + 1) 1 (termF T a (k + 1) (k + 1))) (PushZero.zeroK T (k + 1)) :=
    PushTrans.eqK_trans (n + 1) hl T hmon (k + 1) _ _ _ (RedK.red_mul (n + 1) hl T hmon (k + 1) 1 _ _)
      (ConstK.const_kill (n + 1) hl T hmon (k + 1) _)
  have r4 : ∀ i, EqK T (k + 1) (RedK.red T (k + 1) 1 (termF T a (k + 1) i)) (termF T a k i) := fun i =>
    PushTrans.eqK_trans (n + 1) hl T hmon (k + 1) _ _ _ (RedK.red_mul (n + 1) hl T hmon (k + 1) 1 _ _)
      (PushK2.mulK_eqK_r (n + 1) hl T hmon (k + 1) _ _ _
        (TiltSharp.sharp_compat n T hmon (TiltShiftN.shiftN T i (a i)) (TiltShiftN.tilt_shiftN T (a i) (ha i) i) k))
  have r5 := ThetaSum.sumK_eqK (n + 1) hl T hmon (k + 1) (fun i => RedK.red T (k + 1) 1 (termF T a (k + 1) i))
    (termF T a k) r4 (k + 1)
  exact PushTrans.eqK_trans (n + 1) hl T hmon (k + 1) _ _ _ r1
    (PushTrans.eqK_trans (n + 1) hl T hmon (k + 1) _ _ _ (PushK2.addK_eqK (n + 1) hl T hmon (k + 1) _ _ _ _ r2 r3)
      (PushTrans.eqK_trans (n + 1) hl T hmon (k + 1) _ _ _ (ThetaSum.add_zero' (n + 1) hl T hmon (k + 1) _) r5))

end ThetaCompat

#print axioms ThetaCompat.termF
#print axioms ThetaCompat.thetaK
#print axioms ThetaCompat.theta_compat
