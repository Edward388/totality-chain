/-
  lang/SharpZero — the zero of the tilt under the sharp map (LGL P2d-3, K7c; preparing theta([x]) = x♯): 0^(j+1) = 0
  and c·0 = 0 in O/l^k (pow_zeroK, mul_zero'), every root of the zero tilt sequence is zero (shiftN_zero), so
  (0^(1/l^i))♯_k = 0 (sharp_zeroS; l^k = j + 1 by pos_succ).
    pos_succ, pow_zeroK, mul_zero', shiftN_zero, sharp_zeroS
  Lean 4 core plus lang/TiltShiftN, lang/PushPow, lang/PushZero, lang/PushK2; proofs by hand, no axioms.
-/
import lang.TiltShiftN
import lang.PushPow
import lang.PushZero
import lang.PushK2

namespace SharpZero

open LibInt (intR)
open NumField (ZP)
open AlgClos (Tower EltK EqK addK mulK powK)
open PowIterK (cast)
open TiltSharp (sharp)
open PushZero (zeroK)

theorem pos_succ : ∀ a : Nat, 0 < a → Exists fun j : Nat => a = j + 1
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | j + 1, _ => ⟨j, rfl⟩

/-- **0^(j+1) = 0.** -/
theorem pow_zeroK (l : Nat) (hl : 0 < l) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one]) (k : Nat) (j : Nat) :
    EqK T k (powK T k (zeroK T k) (j + 1)) (zeroK T k) :=
  PushTrans.eqK_trans l hl T hmon k _ _ _ (PushPow.pow_succ l hl T hmon k (zeroK T k) j)
    (PushZero.zero_mul l T hmon k _)

/-- **c · 0 = 0.** -/
theorem mul_zero' (l : Nat) (hl : 0 < l) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one]) (k : Nat) (c : EltK T k) :
    EqK T k (mulK T k c (zeroK T k)) (zeroK T k) :=
  PushTrans.eqK_trans l hl T hmon k _ _ _ (PushK2.mulK_comm l T hmon k c (zeroK T k)) (PushZero.zero_mul l T hmon k c)

/-- **every root of the zero tilt sequence is zero.** -/
theorem shiftN_zero {l : Nat} (T : Tower l) : ∀ i j, TiltShiftN.shiftN T i (Tilt.zeroT T) j = zeroK T 1
  | 0, _ => rfl
  | i + 1, j => shiftN_zero T i (j + 1)

/-- **(0^(1/l^i))♯_k = 0 (l = n + 1).** -/
theorem sharp_zeroS (n : Nat) (T : Tower (n + 1)) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one]) (i k : Nat) :
    EqK T (k + 1) (sharp T (TiltShiftN.shiftN T i (Tilt.zeroT T)) k) (zeroK T (k + 1)) := by
  have hl : 0 < n + 1 := Nat.succ_pos n
  obtain ⟨j, hj⟩ := pos_succ ((n + 1) ^ k) (SeqComp.pow_pos' (n + 1) hl k)
  show EqK T (k + 1) (powK T (k + 1) (cast T 1 (k + 1) (TiltShiftN.shiftN T i (Tilt.zeroT T) k)) ((n + 1) ^ k))
    (zeroK T (k + 1))
  rw [shiftN_zero T i k, hj]
  exact pow_zeroK (n + 1) hl T hmon (k + 1) j

end SharpZero

#print axioms SharpZero.pos_succ
#print axioms SharpZero.pow_zeroK
#print axioms SharpZero.mul_zero'
#print axioms SharpZero.shiftN_zero
#print axioms SharpZero.sharp_zeroS
