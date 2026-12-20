/-
  lang/PowIterK — iterating lang/PowLiftK: if x ≡ y modulo l^(k+1) then x^(l^r) ≡ y^(l^r) modulo l^(k+r+1)
  (LGL P2d-3, K7c; the convergence behind the sharp map x ↦ lim x_n^(l^n) of the tilt). Elements of O/l^j for
  different j are related by cast (same level and representative). The step r → r + 1 applies powK_lift to
  x^(l^r), y^(l^r) and uses (x^(l^r))^l = x^(l^(r+1)) (lang/FrobIterK.pow_mulK)              (powK_lift_iter).
    cast, powK_lift_iter
  Lean 4 core plus lang/PowLiftK, lang/FrobIterK; proofs by hand, no axioms.
-/
import lang.PowLiftK
import lang.FrobIterK

namespace PowIterK

open LibInt (intR)
open NumField (ZP)
open AlgClos (Tower EltK EqK powK)

/-- the same level and representative, read modulo another power of l. -/
def cast {l : Nat} (T : Tower l) (a b : Nat) (x : EltK T a) : EltK T b := ⟨x.lev, x.a⟩

/-- **x ≡ y modulo l^(k+1) gives x^(l^r) ≡ y^(l^r) modulo l^(k+r+1) (l = n + 1).** -/
theorem powK_lift_iter (n : Nat) (T : Tower (n + 1)) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (k : Nat) : ∀ r (x y : EltK T (k + r + 1)), EqK T (k + 1) (cast T _ (k + 1) x) (cast T _ (k + 1) y) →
      EqK T (k + r + 1) (powK T (k + r + 1) x ((n + 1) ^ r)) (powK T (k + r + 1) y ((n + 1) ^ r))
  | 0, x, y, h => by
    have hl : 0 < n + 1 := Nat.succ_pos n
    exact PushTrans.eqK_trans (n + 1) hl T hmon (k + 1) _ _ _ (FrobIterK.pow_oneK (n + 1) T hmon (k + 1) x)
      (PushTrans.eqK_trans (n + 1) hl T hmon (k + 1) _ _ _ h
        (PushEq.eqK_symm (n + 1) hl T hmon (k + 1) _ _ (FrobIterK.pow_oneK (n + 1) T hmon (k + 1) y)))
  | r + 1, x, y, h => by
    have hl : 0 < n + 1 := Nat.succ_pos n
    have ih := powK_lift_iter n T hmon k r (cast T _ (k + r + 1) x) (cast T _ (k + r + 1) y) h
    have L := PowLiftK.powK_lift n T hmon (k + r) (powK T (k + r + 1 + 1) x ((n + 1) ^ r))
      (powK T (k + r + 1 + 1) y ((n + 1) ^ r)) ih
    exact PushTrans.eqK_trans (n + 1) hl T hmon (k + r + 1 + 1) _ _ _
      (PushEq.eqK_symm (n + 1) hl T hmon (k + r + 1 + 1) _ _
        (FrobIterK.pow_mulK (n + 1) T hmon (k + r + 1 + 1) x ((n + 1) ^ r) (n + 1)))
      (PushTrans.eqK_trans (n + 1) hl T hmon (k + r + 1 + 1) _ _ _ L
        (FrobIterK.pow_mulK (n + 1) T hmon (k + r + 1 + 1) y ((n + 1) ^ r) (n + 1)))

end PowIterK

#print axioms PowIterK.cast
#print axioms PowIterK.powK_lift_iter
