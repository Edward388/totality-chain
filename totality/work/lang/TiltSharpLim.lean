/-
  lang/TiltSharpLim — the limit formula for the sharp map of a sum (LGL P2d-3, K7c): for tilt sequences x, y
  (l = j + 2 prime) and every m,
      (x + y)♯_k ≡ (x_(k+m)' + y_(k+m)')^(l^(k+m))  modulo l^(k+1),  ' = lift to O/l^(k+m+1)     (sharp_add_far),
  from lang/TiltSharpAdd.sharp_add_lift at k + m (reduced to l^(k+1) with lang/RedK.red_eqK) and
  lang/TiltSharpFar.sharp_far for the tilt sequence x + y (lang/TiltRing.tilt_add). This is the finite-level form of
  (x + y)♯ = lim_m (x^(1/l^m)♯ + y^(1/l^m)♯)^(l^m).
    sharp_add_far
  Lean 4 core plus lang/TiltSharpAdd, lang/TiltSharpFar, lang/TiltRing; proofs by hand, no axioms.
-/
import lang.TiltSharpAdd
import lang.TiltSharpFar
import lang.TiltRing

namespace TiltSharpLim

open LibInt (intR)
open NumField (ZP)
open AlgClos (Tower EltK EqK addK powK)
open PowIterK (cast)
open TiltSharp (sharp)
open FTAChain (Dv)

/-- **(x + y)♯_k ≡ (x_(k+m)' + y_(k+m)')^(l^(k+m)) modulo l^(k+1) (l = j + 2 prime).** -/
theorem sharp_add_far (j : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (T : Tower (j + 1 + 1))
    (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one]) (x y : Nat → EltK T 1) (hx : Tilt.IsTilt T x)
    (hy : Tilt.IsTilt T y) (k m : Nat) :
    EqK T (k + 1) (sharp T (Tilt.addT T x y) k)
      (cast T (k + m + 1) (k + 1) (powK T (k + m + 1)
        (addK T (k + m + 1) (cast T 1 (k + m + 1) (x (k + m))) (cast T 1 (k + m + 1) (y (k + m))))
        ((j + 1 + 1) ^ (k + m)))) := by
  have hl : 0 < j + 1 + 1 := Nat.succ_pos _
  have hs := TiltSharpAdd.sharp_add_lift (j + 1) T hmon x y (k + m)
  have c2 := TiltSharpFar.eqK_lev T (k + m + 1) (k + 1 + m) (TiltSharpFar.lev_swap1 k m) _ _ hs
  have c3 := RedK.red_eqK (j + 1 + 1) hl T hmon (k + 1) m _ _ c2
  have far := TiltSharpFar.sharp_far (j + 1) T hmon (Tilt.addT T x y) (TiltRing.tilt_add j hpr T hmon x y hx hy) k m
  exact PushTrans.eqK_trans (j + 1 + 1) hl T hmon (k + 1) _ _ _
    (PushEq.eqK_symm (j + 1 + 1) hl T hmon (k + 1) _ _ far) c3

end TiltSharpLim

#print axioms TiltSharpLim.sharp_add_far
