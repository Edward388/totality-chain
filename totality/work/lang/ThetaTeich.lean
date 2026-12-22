/-
  lang/ThetaTeich — theta on Teichmüller representatives (LGL P2d-3, K7c): for the Witt-type datum [x] = (x, 0, 0, …)
  (teich), every term l^i (0^(1/l^i))♯_k with i ≥ 1 vanishes (term_succ, lang/SharpZero), the sum collapses to its
  first term (sum_head), and that term is 1 · x♯_k, so
      theta_k([x]) ≡ x♯_k  modulo l^(k+1)                                                       (theta_teich).
    teich, term_succ, sum_head, theta_teich
  Lean 4 core plus lang/ThetaCompat, lang/SharpZero; proofs by hand, no axioms.
-/
import lang.ThetaCompat
import lang.SharpZero

namespace ThetaTeich

open LibInt (intR)
open NumField (ZP)
open AlgClos (Tower EltK EqK addK mulK powK)
open PowIterK (cast)
open TiltSharp (sharp)
open PushZero (zeroK)

open ThetaSum (sumK)
open ThetaCompat (termF thetaK)

/-- the Teichmüller representative [x] = (x, 0, 0, …). -/
def teich {l : Nat} (T : Tower l) (x : Nat → EltK T 1) : Nat → Nat → EltK T 1
  | 0 => x
  | _ + 1 => Tilt.zeroT T

/-- **the terms after the first vanish.** -/
theorem term_succ (n : Nat) (T : Tower (n + 1)) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one]) (x : Nat → EltK T 1) (k i : Nat) :
    EqK T (k + 1) (termF T (teich T x) k (i + 1)) (zeroK T (k + 1)) := by
  have hl : 0 < n + 1 := Nat.succ_pos n
  exact PushTrans.eqK_trans (n + 1) hl T hmon (k + 1) _ _ _
    (PushK2.mulK_eqK_r (n + 1) hl T hmon (k + 1) _ _ _ (SharpZero.sharp_zeroS n T hmon (i + 1) k))
    (SharpZero.mul_zero' (n + 1) hl T hmon (k + 1) _)

/-- **the sum collapses to its first term.** -/
theorem sum_head (n : Nat) (T : Tower (n + 1)) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one]) (x : Nat → EltK T 1) (k : Nat) :
    ∀ m, EqK T (k + 1) (sumK T (k + 1) (termF T (teich T x) k) (m + 1)) (termF T (teich T x) k 0)
  | 0 => PushZero.zero_add (n + 1) T hmon (k + 1) _
  | m + 1 => by
    have hl : 0 < n + 1 := Nat.succ_pos n
    exact PushTrans.eqK_trans (n + 1) hl T hmon (k + 1) _ _ _
      (PushK2.addK_eqK (n + 1) hl T hmon (k + 1) _ _ _ _ (sum_head n T hmon x k m) (term_succ n T hmon x k m))
      (ThetaSum.add_zero' (n + 1) hl T hmon (k + 1) _)

/-- **theta_k([x]) ≡ x♯_k modulo l^(k+1).** -/
theorem theta_teich (n : Nat) (T : Tower (n + 1)) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one]) (x : Nat → EltK T 1) (k : Nat) :
    EqK T (k + 1) (thetaK T (teich T x) k) (sharp T x k) := by
  have hl : 0 < n + 1 := Nat.succ_pos n
  exact PushTrans.eqK_trans (n + 1) hl T hmon (k + 1) _ _ _ (sum_head n T hmon x k k)
    (PushOne.one_mul (n + 1) hl T hmon (k + 1) (sharp T x k))

end ThetaTeich

#print axioms ThetaTeich.teich
#print axioms ThetaTeich.term_succ
#print axioms ThetaTeich.sum_head
#print axioms ThetaTeich.theta_teich
