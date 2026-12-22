/-
  lang/TiltSharpAdd — the sharp map of a sum of tilt sequences through lifts (LGL P2d-3, K7c): a sum computed in O/l
  and the same sum of the lifts computed in O/l^(k+1) agree modulo l (add_cast, from lang/PushKCompat, as
  lang/TiltSharpMul.mul_cast for products), so lang/PowIterK.powK_lift_iter gives
      (x + y)♯_k ≡ (x_k' + y_k')^(l^k)  modulo l^(k+1),  x_k', y_k' the lifts of x_k, y_k     (sharp_add_lift).
  The sharp map is not additive; this is the first step of the limit formula (x + y)♯ = lim (x_(k+m)' + y_(k+m)')^(l^(k+m)).
    add_cast, sharp_add_lift
  Lean 4 core plus lang/TiltSharpMul; proofs by hand, no axioms.
-/
import lang.TiltSharpMul

namespace TiltSharpAdd

open LibInt (intR)
open NumField (ZP addZ)
open AlgClos (Tower pushTo EltK EqK addK powK)
open PowIterK (cast)
open TiltSharp (sharp)

/-- **a sum in O/l^(k+1), read in O/l, is the sum in O/l.** -/
theorem add_cast (n : Nat) (T : Tower (n + 1)) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (k : Nat) (a b : EltK T 1) :
    EqK T 1 (cast T (k + 1) 1 (addK T (k + 1) (cast T 1 (k + 1) a) (cast T 1 (k + 1) b))) (addK T 1 a b) := by
  have hl : 0 < n + 1 := Nat.succ_pos n
  refine ⟨0, 0, rfl, ?_⟩
  obtain ⟨g, hg⟩ := hmon (a.lev + b.lev)
  have hpos := SeqComp.pow_pos' (n + 1) hl 1
  have c1 := PushKCompat.push_k_compat (n + 1) hl T hmon 1 k a.lev a.a b.lev
  have c2 := PushKCompat.push_k_compat (n + 1) hl T hmon 1 k b.lev b.a a.lev
  rw [TiltSharpMul.one_add' k] at c1 c2
  rw [RedK.lev_comm a.lev b.lev] at c2
  rw [hg] at c1 c2
  show GalRepW.EqW (T.h (a.lev + b.lev)) (Int.ofNat ((n + 1) ^ 1))
    (addZ (pushTo T (k + 1) a.lev b.lev a.a) (pushTo T (k + 1) b.lev a.lev b.a))
    (addZ (pushTo T 1 a.lev b.lev a.a) (pushTo T 1 b.lev a.lev b.a))
  rw [hg]
  exact PushK.eqw_add_l g _ _ _ _ ((n + 1) ^ 1) hpos c1 c2

/-- **(x + y)♯_k ≡ (x_k' + y_k')^(l^k) modulo l^(k+1).** -/
theorem sharp_add_lift (n : Nat) (T : Tower (n + 1)) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (x y : Nat → EltK T 1) (k : Nat) :
    EqK T (k + 1) (sharp T (Tilt.addT T x y) k)
      (powK T (k + 1) (addK T (k + 1) (cast T 1 (k + 1) (x k)) (cast T 1 (k + 1) (y k))) ((n + 1) ^ k)) := by
  have hl : 0 < n + 1 := Nat.succ_pos n
  have A := PushEq.eqK_symm (n + 1) hl T hmon 1 _ _ (add_cast n T hmon k (x k) (y k))
  have h1 := PowIterK.powK_lift_iter n T hmon 0 k (cast T 1 (0 + k + 1) (addK T 1 (x k) (y k)))
    (cast T (k + 1) (0 + k + 1) (addK T (k + 1) (cast T 1 (k + 1) (x k)) (cast T 1 (k + 1) (y k)))) A
  rw [TiltSharp.zero_add' k] at h1
  exact h1

end TiltSharpAdd

#print axioms TiltSharpAdd.add_cast
#print axioms TiltSharpAdd.sharp_add_lift
