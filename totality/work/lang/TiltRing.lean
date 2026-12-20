/-
  lang/TiltRing — the tilt sequences of lang/Tilt are closed under the ring operations (LGL P2d-0, K7c; towards
  O_(C_l)^♭ = lim_(x ↦ x^l) O/l). For l = j + 2 prime and a tower T, a tilt sequence is x : Nat → O/l with
  x(n+1)^l = x(n) up to EqK (lang/Tilt.IsTilt). The constant 1 (Tilt.oneT) is one (tilt_one, lang/FrobMul.one_pow); componentwise products (Tilt.mulT)
  are (tilt_mul: (ab)^l = a^l b^l, lang/FrobMul.powK_mul), and so are componentwise sums (Tilt.addT; tilt_add:
  (a + b)^l = a^l + b^l modulo l, lang/FrobLayer.frobK), using that sums and products are well defined
  (lang/PushK, lang/PushK2).
    tilt_one, tilt_mul, tilt_add
  Lean 4 core plus lang/Tilt, lang/FrobMul, lang/PushK2; proofs by hand, no axioms.
-/
import lang.Tilt
import lang.FrobMul
import lang.FrobIterK
import lang.PushK2

namespace TiltRing

open LibInt (intR)
open NumField (ZP)
open AlgClos (Tower EltK EqK addK mulK powK)
open PushOne (oneK)
open FTAChain (Dv)
open Tilt (IsTilt addT mulT oneT)

theorem tilt_one (l : Nat) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one]) :
    IsTilt T (oneT T) := fun _ => FrobMul.one_pow l T hmon 1 l

/-- **componentwise products of tilt sequences are tilt sequences.** -/
theorem tilt_mul (l : Nat) (hl : 0 < l) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (x y : Nat → EltK T 1) (hx : IsTilt T x) (hy : IsTilt T y) : IsTilt T (mulT T x y) := fun n =>
  PushTrans.eqK_trans l hl T hmon 1 _ _ _ (FrobMul.powK_mul l hl T hmon 1 (x (n + 1)) (y (n + 1)) l)
    (PushTrans.eqK_trans l hl T hmon 1 _ _ _ (PushK.mulK_eqK_l l hl T hmon 1 _ _ _ (hx n))
      (PushK2.mulK_eqK_r l hl T hmon 1 _ _ _ (hy n)))

/-- **componentwise sums of tilt sequences are tilt sequences (l prime).** -/
theorem tilt_add (j : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (T : Tower (j + 1 + 1))
    (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one]) (x y : Nat → EltK T 1) (hx : IsTilt T x)
    (hy : IsTilt T y) : IsTilt T (addT T x y) := fun n =>
  have hl : 0 < j + 1 + 1 := Nat.succ_pos _
  PushTrans.eqK_trans _ hl T hmon 1 _ _ _ (FrobLayer.frobK j hpr T hmon (x (n + 1)) (y (n + 1)))
    (PushTrans.eqK_trans _ hl T hmon 1 _ _ _ (PushK.addK_eqK_l _ hl T hmon 1 _ _ _ (hx n))
      (PushK2.addK_eqK_r _ hl T hmon 1 _ _ _ (hy n)))

end TiltRing

#print axioms TiltRing.tilt_one
#print axioms TiltRing.tilt_mul
#print axioms TiltRing.tilt_add
