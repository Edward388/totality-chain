/-
  lang/TiltShiftN — iterated roots in the tilt (LGL P2d-3, K7c; the terms [x^(1/l^i)]♯ l^i of theta): shiftN i x =
  x^(1/l^i) is a tilt sequence (tilt_shiftN) and
      (shiftN i x)♯_k^(l^i) ≡ x♯_k  modulo l^(k+1)                                              (sharp_shiftN_pow),
  by induction on i: lang/TiltShift.sharp_shift_pow raised to the l^i-th power (lang/PushPow.powK_eqK), the
  exponent law (lang/FrobIterK.pow_mulK, l l^i = l^(i+1)) and the induction hypothesis.
    shiftN, tilt_shiftN, sharp_shiftN_pow
  Lean 4 core plus lang/TiltShift, lang/PushPow; proofs by hand, no axioms.
-/
import lang.TiltShift
import lang.PushPow

namespace TiltShiftN

open LibInt (intR)
open NumField (ZP)
open AlgClos (Tower EltK EqK powK)
open PowIterK (cast)
open TiltSharp (sharp)

/-- x^(1/l^i). -/
def shiftN {l : Nat} (T : Tower l) : Nat → (Nat → EltK T 1) → Nat → EltK T 1
  | 0, x => x
  | i + 1, x => TiltShift.shift T (shiftN T i x)

/-- **iterated shifts of a tilt sequence are tilt sequences.** -/
theorem tilt_shiftN {l : Nat} (T : Tower l) (x : Nat → EltK T 1) (hx : Tilt.IsTilt T x) :
    ∀ i, Tilt.IsTilt T (shiftN T i x)
  | 0 => hx
  | i + 1 => TiltShift.tilt_shift T _ (tilt_shiftN T x hx i)

/-- **(x^(1/l^i))♯_k^(l^i) ≡ x♯_k modulo l^(k+1) (l = n + 1).** -/
theorem sharp_shiftN_pow (n : Nat) (T : Tower (n + 1)) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (x : Nat → EltK T 1) (hx : Tilt.IsTilt T x) (k : Nat) :
    ∀ i, EqK T (k + 1) (powK T (k + 1) (sharp T (shiftN T i x) k) ((n + 1) ^ i)) (sharp T x k)
  | 0 => FrobIterK.pow_oneK (n + 1) T hmon (k + 1) (sharp T x k)
  | i + 1 => by
    have hl : 0 < n + 1 := Nat.succ_pos n
    have s1 := TiltShift.sharp_shift_pow n T hmon (shiftN T i x) (tilt_shiftN T x hx i) k
    have s2 := PushPow.powK_eqK (n + 1) hl T hmon (k + 1) _ _ s1 ((n + 1) ^ i)
    have ih := sharp_shiftN_pow n T hmon x hx k i
    have pm := FrobIterK.pow_mulK (n + 1) T hmon (k + 1) (sharp T (TiltShift.shift T (shiftN T i x)) k)
      (n + 1) ((n + 1) ^ i)
    rw [TiltSharp.exp_succ (n + 1) i] at pm
    exact PushTrans.eqK_trans (n + 1) hl T hmon (k + 1) _ _ _ (PushEq.eqK_symm (n + 1) hl T hmon (k + 1) _ _ pm)
      (PushTrans.eqK_trans (n + 1) hl T hmon (k + 1) _ _ _ s2 ih)

end TiltShiftN

#print axioms TiltShiftN.shiftN
#print axioms TiltShiftN.tilt_shiftN
#print axioms TiltShiftN.sharp_shiftN_pow
