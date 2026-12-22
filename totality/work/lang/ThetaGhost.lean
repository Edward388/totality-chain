/-
  lang/ThetaGhost — theta_k as a ghost component (LGL P2d-3, K7c; towards the additivity of theta through the Witt
  polynomials of lang/WittPoly): with lifts y_i = (a_i)_(k+i)' to O/l^(k+1),
      theta_k(a) = Σ_(i ≤ k) l^i y_i^(l^k)                                                       (ghostF, theta_ghost),
  i.e. the ghost component w_k of the Witt vector (y_i^(l^i))_i, since (y_i^(l^i))^(l^(k−i)) = y_i^(l^k). The two sums
  agree term by term (lang/ShiftNEq.sharp_shiftN_at), so the congruence is an equality of representatives.
    ghostF, theta_ghost
  Lean 4 core plus lang/ThetaCompat, lang/ShiftNEq; proofs by hand, no axioms.
-/
import lang.ThetaCompat
import lang.ShiftNEq

namespace ThetaGhost

open LibInt (intR)
open NumField (ZP)
open AlgClos (Tower EltK EqK addK mulK powK)
open PowIterK (cast)
open TiltSharp (sharp)

open ConstK (cK)
open ThetaSum (sumK)
open ThetaCompat (termF thetaK)

/-- the term l^i ((a_i)_(k+i)')^(l^k). -/
def ghostF {l : Nat} (T : Tower l) (a : Nat → Nat → EltK T 1) (k i : Nat) : EltK T (k + 1) :=
  mulK T (k + 1) (cK T (k + 1) (Int.ofNat (l ^ i))) (powK T (k + 1) (cast T 1 (k + 1) (a i (k + i))) (l ^ k))

/-- **theta_k(a) = Σ_(i ≤ k) l^i ((a_i)_(k+i)')^(l^k).** -/
theorem theta_ghost (n : Nat) (T : Tower (n + 1)) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one]) (a : Nat → Nat → EltK T 1) (k : Nat) :
    EqK T (k + 1) (thetaK T a k) (sumK T (k + 1) (ghostF T a k) (k + 1)) :=
  ThetaSum.sumK_eqK (n + 1) (Nat.succ_pos n) T hmon (k + 1) _ _ (fun i => by
    show EqK T (k + 1) (mulK T (k + 1) (cK T (k + 1) (Int.ofNat ((n + 1) ^ i))) (sharp T (TiltShiftN.shiftN T i (a i)) k))
      (ghostF T a k i)
    rw [ShiftNEq.sharp_shiftN_at T (a i) i k]
    exact PushEq.eqK_refl (n + 1) T hmon (k + 1) _) (k + 1)

end ThetaGhost

#print axioms ThetaGhost.ghostF
#print axioms ThetaGhost.theta_ghost
