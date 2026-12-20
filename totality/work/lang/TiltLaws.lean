/-
  lang/TiltLaws — the ring laws of the tilt O♭ (lang/Tilt), componentwise from those of O_(Q̄_l)/l: sums and
  products are associative (addT_assoc, mulT_assoc, from lang/PushAssoc), the product distributes over the sum
  (mulT_add, lang/PushDist), 0 and 1 are neutral (zeroT_add, oneT_mul, lang/PushZero, lang/PushOne), all up to
  lang/Tilt.EqT. With lang/TiltRing and lang/TiltEq this makes O♭ a commutative ring up to EqT (LGL P2d-3, K7c).
    addT_assoc, mulT_assoc, mulT_add, zeroT_add, oneT_mul
  Lean 4 core plus lang/Tilt, lang/PushAssoc, lang/PushDist, lang/PushZero, lang/PushOne; proofs by hand,
  no axioms.
-/
import lang.Tilt
import lang.PushAssoc
import lang.PushDist
import lang.PushZero
import lang.PushOne

namespace TiltLaws

open LibInt (intR)
open NumField (ZP)
open AlgClos (Tower EltK EqK)
open Tilt (EqT addT mulT zeroT oneT)

theorem addT_assoc (l : Nat) (hl : 0 < l) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one]) (x y z : Nat → EltK T 1) :
    EqT T (addT T (addT T x y) z) (addT T x (addT T y z)) := fun n =>
  PushAssoc.addK_assoc l hl T hmon 1 (x n) (y n) (z n)

theorem mulT_assoc (l : Nat) (hl : 0 < l) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one]) (x y z : Nat → EltK T 1) :
    EqT T (mulT T (mulT T x y) z) (mulT T x (mulT T y z)) := fun n =>
  PushAssoc.mulK_assoc l hl T hmon 1 (x n) (y n) (z n)

/-- **the product distributes over the sum.** -/
theorem mulT_add (l : Nat) (hl : 0 < l) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one]) (x y z : Nat → EltK T 1) :
    EqT T (mulT T x (addT T y z)) (addT T (mulT T x y) (mulT T x z)) := fun n =>
  PushDist.mulK_add l hl T hmon 1 (x n) (y n) (z n)

theorem zeroT_add (l : Nat) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one]) (x : Nat → EltK T 1) : EqT T (addT T (zeroT T) x) x := fun n =>
  PushZero.zero_add l T hmon 1 (x n)

theorem oneT_mul (l : Nat) (hl : 0 < l) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one]) (x : Nat → EltK T 1) : EqT T (mulT T (oneT T) x) x :=
  fun n => PushOne.one_mul l hl T hmon 1 (x n)

end TiltLaws

#print axioms TiltLaws.addT_assoc
#print axioms TiltLaws.mulT_assoc
#print axioms TiltLaws.mulT_add
#print axioms TiltLaws.zeroT_add
#print axioms TiltLaws.oneT_mul
