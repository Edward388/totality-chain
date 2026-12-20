/-
  lang/TiltSharp — the sharp map of the tilt (LGL P2d-3, K7c): for a tilt sequence x (x_(n+1)^l = x_n in O/l),
  x♯_k = (any lift of x_k)^(l^k) in O/l^(k+1) (sharp; the lift is lang/PowIterK.cast, same representative). The
  values are compatible: x♯_(k+1) ≡ x♯_k modulo l^(k+1) (sharp_compat), because x♯_(k+1) = (x_(k+1)^l)^(l^k)
  (lang/FrobIterK.pow_mulK) and x_(k+1)^l ≡ x_k modulo l, which lang/PowIterK.powK_lift_iter raises to
  modulo l^(k+1). So (x♯_k) is an element of lim O/l^(k+1) = O_(C_l).
    zero_add', exp_succ, sharp, sharp_compat
  Lean 4 core plus lang/PowIterK, lang/Tilt; proofs by hand (lib_nat), no axioms.
-/
import lang.PowIterK
import lang.Tilt
import lib.Semi

namespace TiltSharp

open LibInt (intR)
open NumField (ZP)
open AlgClos (Tower EltK EqK powK)
open PowIterK (cast)

theorem zero_add' : ∀ k : Nat, 0 + k = k
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (zero_add' k)

theorem exp_succ (l k : Nat) : l * l ^ k = l ^ (k + 1) := by
  show l * l ^ k = l ^ k * l
  lib_nat

/-- x♯_k = x_k^(l^k) in O/l^(k+1). -/
def sharp {l : Nat} (T : Tower l) (x : Nat → EltK T 1) (k : Nat) : EltK T (k + 1) :=
  powK T (k + 1) (cast T 1 (k + 1) (x k)) (l ^ k)

/-- **x♯_(k+1) ≡ x♯_k modulo l^(k+1) (l = n + 1).** -/
theorem sharp_compat (n : Nat) (T : Tower (n + 1)) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (x : Nat → EltK T 1) (hx : Tilt.IsTilt T x) (k : Nat) :
    EqK T (k + 1) (cast T (k + 1 + 1) (k + 1) (sharp T x (k + 1))) (sharp T x k) := by
  have hl : 0 < n + 1 := Nat.succ_pos n
  have h1 := PowIterK.powK_lift_iter n T hmon 0 k (cast T 1 (0 + k + 1) (powK T 1 (x (k + 1)) (n + 1)))
    (cast T 1 (0 + k + 1) (x k)) (hx k)
  rw [zero_add' k] at h1
  have pm := FrobIterK.pow_mulK (n + 1) T hmon (k + 1) (cast T 1 (k + 1) (x (k + 1))) (n + 1) ((n + 1) ^ k)
  rw [exp_succ (n + 1) k] at pm
  exact PushTrans.eqK_trans (n + 1) hl T hmon (k + 1) _ _ _ (PushEq.eqK_symm (n + 1) hl T hmon (k + 1) _ _ pm) h1

end TiltSharp

#print axioms TiltSharp.zero_add'
#print axioms TiltSharp.exp_succ
#print axioms TiltSharp.sharp
#print axioms TiltSharp.sharp_compat
