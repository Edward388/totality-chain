/-
  lang/TiltShift — the l-th root in the tilt (LGL P2d-3, K7c; preparing theta: W(O♭) → O_(C_l)): for a tilt sequence
  x, the shifted sequence shift x = (x_(n+1)) is again a tilt sequence (tilt_shift), it is x^(1/l), and its sharp
  value raised to the l-th power is x♯:
      (shift x)♯_k^l ≡ x♯_k  modulo l^(k+1)                                                    (sharp_shift_pow),
  since (x_(k+1)^(l^k))^l = x_(k+1)^(l^(k+1)) (lang/FrobIterK.pow_mulK) and that is x♯_(k+1), which is x♯_k modulo
  l^(k+1) (lang/TiltSharp.sharp_compat).
    shift, tilt_shift, sharp_shift_pow
  Lean 4 core plus lang/TiltSharp; proofs by hand, no axioms.
-/
import lang.TiltSharp

namespace TiltShift

open LibInt (intR)
open NumField (ZP)
open AlgClos (Tower EltK EqK powK)
open PowIterK (cast)
open TiltSharp (sharp)

/-- x^(1/l): the shifted sequence. -/
def shift {l : Nat} (T : Tower l) (x : Nat → EltK T 1) : Nat → EltK T 1 := fun n => x (n + 1)

/-- **the shift of a tilt sequence is a tilt sequence.** -/
theorem tilt_shift {l : Nat} (T : Tower l) (x : Nat → EltK T 1) (hx : Tilt.IsTilt T x) :
    Tilt.IsTilt T (shift T x) := fun n => hx (n + 1)

/-- **(shift x)♯_k^l ≡ x♯_k modulo l^(k+1) (l = n + 1).** -/
theorem sharp_shift_pow (n : Nat) (T : Tower (n + 1)) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (x : Nat → EltK T 1) (hx : Tilt.IsTilt T x) (k : Nat) :
    EqK T (k + 1) (powK T (k + 1) (sharp T (shift T x) k) (n + 1)) (sharp T x k) := by
  have hl : 0 < n + 1 := Nat.succ_pos n
  have pm := FrobIterK.pow_mulK (n + 1) T hmon (k + 1) (cast T 1 (k + 1) (x (k + 1))) ((n + 1) ^ k) (n + 1)
  have c := TiltSharp.sharp_compat n T hmon x hx k
  exact PushTrans.eqK_trans (n + 1) hl T hmon (k + 1) _ _ _ pm c

end TiltShift

#print axioms TiltShift.shift
#print axioms TiltShift.tilt_shift
#print axioms TiltShift.sharp_shift_pow
