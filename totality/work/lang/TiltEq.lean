/-
  lang/TiltEq — equality of tilt sequences (lang/Tilt.EqT, componentwise EqK in O_(Q̄_l)/l) is an equivalence
  relation (eqT_refl, eqT_symm, eqT_trans), respected by the componentwise sum and product (addT_eqT, mulT_eqT,
  from lang/PushK2), and by the tilt condition (tilt_resp: x(n+1)^l = x(n) passes to an equal sequence through
  lang/PushPow.powK_eqK); sum and product are commutative (addT_comm, mulT_comm). With lang/TiltRing this makes
  O♭ a set with well-defined commutative operations (LGL P2d-3, K7c).
    eqT_refl, eqT_symm, eqT_trans, addT_eqT, mulT_eqT, tilt_resp, addT_comm, mulT_comm
  Lean 4 core plus lang/Tilt, lang/PushPow, lang/PushK2; proofs by hand, no axioms.
-/
import lang.Tilt
import lang.PushPow
import lang.PushK2

namespace TiltEq

open LibInt (intR)
open NumField (ZP)
open AlgClos (Tower EltK EqK addK mulK powK)
open Tilt (IsTilt EqT addT mulT)

theorem eqT_refl (l : Nat) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (x : Nat → EltK T 1) : EqT T x x := fun n => PushEq.eqK_refl l T hmon 1 (x n)

theorem eqT_symm (l : Nat) (hl : 0 < l) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (x y : Nat → EltK T 1) (h : EqT T x y) : EqT T y x := fun n => PushEq.eqK_symm l hl T hmon 1 _ _ (h n)

theorem eqT_trans (l : Nat) (hl : 0 < l) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (x y z : Nat → EltK T 1) (h1 : EqT T x y) (h2 : EqT T y z) : EqT T x z := fun n =>
  PushTrans.eqK_trans l hl T hmon 1 _ _ _ (h1 n) (h2 n)

/-- **the sum respects equality.** -/
theorem addT_eqT (l : Nat) (hl : 0 < l) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (x x' y y' : Nat → EltK T 1) (hx : EqT T x x') (hy : EqT T y y') : EqT T (addT T x y) (addT T x' y') := fun n =>
  PushK2.addK_eqK l hl T hmon 1 _ _ _ _ (hx n) (hy n)

/-- **the product respects equality.** -/
theorem mulT_eqT (l : Nat) (hl : 0 < l) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (x x' y y' : Nat → EltK T 1) (hx : EqT T x x') (hy : EqT T y y') : EqT T (mulT T x y) (mulT T x' y') := fun n =>
  PushK2.mulK_eqK l hl T hmon 1 _ _ _ _ (hx n) (hy n)

/-- **a sequence equal to a tilt sequence is a tilt sequence.** -/
theorem tilt_resp (l : Nat) (hl : 0 < l) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (x y : Nat → EltK T 1) (hx : IsTilt T x) (h : EqT T x y) : IsTilt T y := fun n =>
  PushTrans.eqK_trans l hl T hmon 1 _ _ _
    (PushPow.powK_eqK l hl T hmon 1 _ _ (PushEq.eqK_symm l hl T hmon 1 _ _ (h (n + 1))) l)
    (PushTrans.eqK_trans l hl T hmon 1 _ _ _ (hx n) (h n))

theorem addT_comm (l : Nat) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (x y : Nat → EltK T 1) : EqT T (addT T x y) (addT T y x) := fun n => PushK2.addK_comm l T hmon 1 (x n) (y n)

theorem mulT_comm (l : Nat) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (x y : Nat → EltK T 1) : EqT T (mulT T x y) (mulT T y x) := fun n => PushK2.mulK_comm l T hmon 1 (x n) (y n)

end TiltEq

#print axioms TiltEq.eqT_refl
#print axioms TiltEq.eqT_symm
#print axioms TiltEq.eqT_trans
#print axioms TiltEq.addT_eqT
#print axioms TiltEq.mulT_eqT
#print axioms TiltEq.tilt_resp
#print axioms TiltEq.addT_comm
#print axioms TiltEq.mulT_comm
