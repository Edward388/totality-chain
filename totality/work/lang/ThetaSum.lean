/-
  lang/ThetaSum — finite sums in O_(Q̄_l)/l^k (LGL P2d-3, K7c; the sum Σ l^i [x_i]♯ of theta): sumK f n =
  f 0 + … + f (n − 1) (sumK); termwise congruent summands give congruent sums (sumK_eqK), reduction modulo a smaller
  power of l commutes with sums (red_sum, lang/RedK.red_add), and x + 0 = x (add_zero').
    sumK, sumK_eqK, red_sum, add_zero'
  Lean 4 core plus lang/RedK, lang/PushZero, lang/PushK2; proofs by hand, no axioms.
-/
import lang.RedK
import lang.PushZero
import lang.PushK2

namespace ThetaSum

open LibInt (intR)
open NumField (ZP)
open AlgClos (Tower EltK EqK addK)

/-- f 0 + … + f (n − 1). -/
def sumK {l : Nat} (T : Tower l) (k : Nat) (f : Nat → EltK T k) : Nat → EltK T k
  | 0 => PushZero.zeroK T k
  | n + 1 => addK T k (sumK T k f n) (f n)

/-- **termwise congruent summands give congruent sums.** -/
theorem sumK_eqK (l : Nat) (hl : 0 < l) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one]) (k : Nat) (f f' : Nat → EltK T k)
    (h : ∀ i, EqK T k (f i) (f' i)) : ∀ n, EqK T k (sumK T k f n) (sumK T k f' n)
  | 0 => PushEq.eqK_refl l T hmon k _
  | n + 1 => PushK2.addK_eqK l hl T hmon k _ _ _ _ (sumK_eqK l hl T hmon k f f' h n) (h n)

/-- **reduction commutes with sums.** -/
theorem red_sum (l : Nat) (hl : 0 < l) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one]) (k r : Nat) (f : Nat → EltK T (k + r)) :
    ∀ n, EqK T k (RedK.red T k r (sumK T (k + r) f n)) (sumK T k (fun i => RedK.red T k r (f i)) n)
  | 0 => PushEq.eqK_refl l T hmon k _
  | n + 1 => PushTrans.eqK_trans l hl T hmon k _ _ _ (RedK.red_add l hl T hmon k r _ _)
      (PushK2.addK_eqK l hl T hmon k _ _ _ _ (red_sum l hl T hmon k r f n) (PushEq.eqK_refl l T hmon k _))

/-- **x + 0 = x.** -/
theorem add_zero' (l : Nat) (hl : 0 < l) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one]) (k : Nat) (x : EltK T k) :
    EqK T k (addK T k x (PushZero.zeroK T k)) x :=
  PushTrans.eqK_trans l hl T hmon k _ _ _ (PushK2.addK_comm l T hmon k x (PushZero.zeroK T k))
    (PushZero.zero_add l T hmon k x)

end ThetaSum

#print axioms ThetaSum.sumK
#print axioms ThetaSum.sumK_eqK
#print axioms ThetaSum.red_sum
#print axioms ThetaSum.add_zero'
