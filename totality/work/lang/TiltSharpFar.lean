/-
  lang/TiltSharpFar — the sharp values of a tilt sequence far out reduce to the near ones (LGL P2d-3, K7c):
      x♯_(k+m) ≡ x♯_k  modulo l^(k+1)  for every m                                             (sharp_far),
  by induction on m from lang/TiltSharp.sharp_compat, moving the level k + m + 1 to (k + 1) + m (eqK_lev, by subst)
  and reducing from l^((k+1)+m) to l^(k+1) with lang/RedK.red_eqK. So (x♯_k) is a Cauchy sequence for the l-adic
  topology, the element x♯ of O_(C_l).
    lev_swap1, eqK_lev, sharp_far
  Lean 4 core plus lang/TiltSharp, lang/RedK; proofs by hand (lib_nat), no axioms.
-/
import lang.TiltSharp
import lang.RedK
import lib.Semi

namespace TiltSharpFar

open LibInt (intR)
open NumField (ZP)
open AlgClos (Tower EltK EqK)
open PowIterK (cast)
open TiltSharp (sharp)

theorem lev_swap1 (k m : Nat) : k + m + 1 = k + 1 + m := by lib_nat

/-- **equality survives renaming the level (j = j').** -/
theorem eqK_lev {l : Nat} (T : Tower l) (j j' : Nat) (e : j = j') (A B : EltK T j) (h : EqK T j A B) :
    EqK T j' (cast T j j' A) (cast T j j' B) := by
  subst e
  exact h

/-- **x♯_(k+m) ≡ x♯_k modulo l^(k+1) (l = n + 1).** -/
theorem sharp_far (n : Nat) (T : Tower (n + 1)) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (x : Nat → EltK T 1) (hx : Tilt.IsTilt T x) (k : Nat) :
    ∀ m, EqK T (k + 1) (cast T (k + m + 1) (k + 1) (sharp T x (k + m))) (sharp T x k)
  | 0 => PushEq.eqK_refl (n + 1) T hmon (k + 1) (sharp T x k)
  | m + 1 => by
    have hl : 0 < n + 1 := Nat.succ_pos n
    have ih := sharp_far n T hmon x hx k m
    have c := TiltSharp.sharp_compat n T hmon x hx (k + m)
    have c2 := eqK_lev T (k + m + 1) (k + 1 + m) (lev_swap1 k m) _ _ c
    have c3 := RedK.red_eqK (n + 1) hl T hmon (k + 1) m _ _ c2
    exact PushTrans.eqK_trans (n + 1) hl T hmon (k + 1) _ _ _ c3 ih

end TiltSharpFar

#print axioms TiltSharpFar.lev_swap1
#print axioms TiltSharpFar.eqK_lev
#print axioms TiltSharpFar.sharp_far
