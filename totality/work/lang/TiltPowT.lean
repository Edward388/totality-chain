/-
  lang/TiltPowT — powers in the tilt and the Frobenius of O♭ (LGL P2d-3, K7c): componentwise powers powT x m of a
  tilt sequence are tilt sequences (tilt_pow: (x_(n+1)^m)^l = (x_(n+1)^l)^m = x_n^m, lang/FrobIterK.pow_mulK and
  lang/PushPow.powK_eqK), and the Frobenius x ↦ x^l of O♭ is inverted by the shift of lang/TiltShift on both sides:
  (shift x)^l = x (root_shift) and shift (x^l) = x (shift_root), up to lang/Tilt.EqT.
    mul_comm', powT, tilt_pow, root_shift, shift_root
  Lean 4 core plus lang/TiltShift, lang/PushPow; proofs by hand (lib_nat), no axioms.
-/
import lang.TiltShift
import lang.PushPow
import lib.Semi

namespace TiltPowT

open LibInt (intR)
open NumField (ZP)
open AlgClos (Tower EltK EqK powK)
open PowIterK (cast)
open TiltSharp (sharp)

theorem mul_comm' (a b : Nat) : a * b = b * a := by lib_nat

/-- componentwise powers. -/
def powT {l : Nat} (T : Tower l) (x : Nat → EltK T 1) (m : Nat) : Nat → EltK T 1 := fun n => powK T 1 (x n) m

/-- **powers of tilt sequences are tilt sequences.** -/
theorem tilt_pow (l : Nat) (hl : 0 < l) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (x : Nat → EltK T 1) (hx : Tilt.IsTilt T x) (m : Nat) : Tilt.IsTilt T (powT T x m) := fun n => by
  have p1 := FrobIterK.pow_mulK l T hmon 1 (x (n + 1)) m l
  have p2 := FrobIterK.pow_mulK l T hmon 1 (x (n + 1)) l m
  have p3 := PushPow.powK_eqK l hl T hmon 1 _ _ (hx n) m
  rw [mul_comm' m l] at p1
  exact PushTrans.eqK_trans l hl T hmon 1 _ _ _ p1
    (PushTrans.eqK_trans l hl T hmon 1 _ _ _ (PushEq.eqK_symm l hl T hmon 1 _ _ p2) p3)

/-- **(x^(1/l))^l = x.** -/
theorem root_shift {l : Nat} (T : Tower l) (x : Nat → EltK T 1) (hx : Tilt.IsTilt T x) :
    Tilt.EqT T (powT T (TiltShift.shift T x) l) x := fun n => hx n

/-- **(x^l)^(1/l) = x.** -/
theorem shift_root {l : Nat} (T : Tower l) (x : Nat → EltK T 1) (hx : Tilt.IsTilt T x) :
    Tilt.EqT T (TiltShift.shift T (powT T x l)) x := fun n => hx n

end TiltPowT

#print axioms TiltPowT.mul_comm'
#print axioms TiltPowT.powT
#print axioms TiltPowT.tilt_pow
#print axioms TiltPowT.root_shift
#print axioms TiltPowT.shift_root
