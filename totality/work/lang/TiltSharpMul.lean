/-
  lang/TiltSharpMul — the sharp map of the tilt is multiplicative (LGL P2d-3, K7c): (xy)♯_k ≡ x♯_k y♯_k modulo
  l^(k+1). A product computed in O/l (carrying with the roots modulo l) and the same product computed in O/l^(k+1)
  agree modulo l (mul_cast, from lang/PushKCompat); lang/PowIterK.powK_lift_iter raises this to the l^k-th powers
  modulo l^(k+1), and powers are multiplicative (lang/FrobMul.powK_mul)                         (sharp_mul).
    one_add', mul_cast, sharp_mul
  Lean 4 core plus lang/TiltSharp, lang/FrobMul, lang/RedK; proofs by hand (lib_nat), no axioms.
-/
import lang.TiltSharp
import lang.FrobMul
import lang.RedK
import lib.Semi

namespace TiltSharpMul

open LibInt (intR)
open NumField (ZP mulZ)
open AlgClos (Tower pushTo EltK EqK mulK powK)
open PowIterK (cast)
open TiltSharp (sharp)

theorem one_add' (k : Nat) : 1 + k = k + 1 := by lib_nat

/-- **a product in O/l^(k+1), read in O/l, is the product in O/l.** -/
theorem mul_cast (n : Nat) (T : Tower (n + 1)) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (k : Nat) (a b : EltK T 1) :
    EqK T 1 (cast T (k + 1) 1 (mulK T (k + 1) (cast T 1 (k + 1) a) (cast T 1 (k + 1) b))) (mulK T 1 a b) := by
  have hl : 0 < n + 1 := Nat.succ_pos n
  refine ⟨0, 0, rfl, ?_⟩
  obtain ⟨g, hg⟩ := hmon (a.lev + b.lev)
  have hpos := SeqComp.pow_pos' (n + 1) hl 1
  have c1 := PushKCompat.push_k_compat (n + 1) hl T hmon 1 k a.lev a.a b.lev
  have c2 := PushKCompat.push_k_compat (n + 1) hl T hmon 1 k b.lev b.a a.lev
  rw [one_add' k] at c1 c2
  rw [RedK.lev_comm a.lev b.lev] at c2
  rw [hg] at c1 c2
  show GalRepW.EqW (T.h (a.lev + b.lev)) (Int.ofNat ((n + 1) ^ 1))
    (mulZ (pushTo T (k + 1) a.lev b.lev a.a) (pushTo T (k + 1) b.lev a.lev b.a))
    (mulZ (pushTo T 1 a.lev b.lev a.a) (pushTo T 1 b.lev a.lev b.a))
  rw [hg]
  exact PushK.eqw_mul_l g _ _ _ _ ((n + 1) ^ 1) hpos c1 c2

/-- **(xy)♯_k ≡ x♯_k y♯_k modulo l^(k+1).** -/
theorem sharp_mul (n : Nat) (T : Tower (n + 1)) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (x y : Nat → EltK T 1) (k : Nat) :
    EqK T (k + 1) (sharp T (Tilt.mulT T x y) k) (mulK T (k + 1) (sharp T x k) (sharp T y k)) := by
  have hl : 0 < n + 1 := Nat.succ_pos n
  have A := PushEq.eqK_symm (n + 1) hl T hmon 1 _ _ (mul_cast n T hmon k (x k) (y k))
  have h1 := PowIterK.powK_lift_iter n T hmon 0 k (cast T 1 (0 + k + 1) (mulK T 1 (x k) (y k)))
    (cast T (k + 1) (0 + k + 1) (mulK T (k + 1) (cast T 1 (k + 1) (x k)) (cast T 1 (k + 1) (y k)))) A
  rw [TiltSharp.zero_add' k] at h1
  have h2 := FrobMul.powK_mul (n + 1) hl T hmon (k + 1) (cast T 1 (k + 1) (x k)) (cast T 1 (k + 1) (y k)) ((n + 1) ^ k)
  exact PushTrans.eqK_trans (n + 1) hl T hmon (k + 1) _ _ _ h1 h2

end TiltSharpMul

#print axioms TiltSharpMul.one_add'
#print axioms TiltSharpMul.mul_cast
#print axioms TiltSharpMul.sharp_mul
