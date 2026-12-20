/-
  lang/PushPow — powers in O_(Q̄_l)/l^k (LGL P2d-0, K7c). AlgClos.powK x n keeps the level of x and takes powZ of
  the representative. Since powZ a (n + 1) = a · powZ a n, carrying both factors x.lev levels up gives
  x^(n+1) = x · x^n up to AlgClos.EqK (pow_succ, lang/PushRing.push_mul), x^0 = 1 (pow_zero, lang/PushOne.push_one),
  and by induction with lang/PushK2.mulK_eqK powers respect EqK (powK_eqK).
    pow_succ, pow_zero, powK_eqK
  Lean 4 core plus lang/PushK2, lang/PushOne; proofs by hand, no axioms.
-/
import lang.PushK2
import lang.PushOne

namespace PushPow

open LibInt (intR)
open NumField (ZP)
open AlgClos (Tower pushTo EltK EqK mulK powK)
open PushOne (oneK nzero_add)

/-- **x^(n+1) = x · x^n up to EqK.** -/
theorem pow_succ (l : Nat) (hl : 0 < l) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (k : Nat) (x : EltK T k) (n : Nat) : EqK T k (powK T k x (n + 1)) (mulK T k x (powK T k x n)) :=
  Exists.intro x.lev (Exists.intro 0 ⟨rfl,
    PushRing.push_mul l hl T hmon k x.lev x.a (GalFin.powZ x.a n) x.lev⟩)

/-- **x^0 = 1 up to EqK.** -/
theorem pow_zero (l : Nat) (hl : 0 < l) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (k : Nat) (x : EltK T k) : EqK T k (powK T k x 0) (oneK T k) := by
  obtain ⟨g, hg⟩ := hmon x.lev
  have E := PushOne.push_one l hl T hmon k 0 x.lev
  rw [nzero_add x.lev, hg] at E
  refine Exists.intro 0 (Exists.intro x.lev ⟨(nzero_add x.lev).symm, ?_⟩)
  show GalRepW.EqW (T.h x.lev) (Int.ofNat (l ^ k)) [intR.one] (pushTo T k 0 x.lev [intR.one])
  rw [hg]
  exact PushEq.eqw_symm_l g _ _ (l ^ k) (SeqComp.pow_pos' l hl k) E

/-- **powers respect EqK.** -/
theorem powK_eqK (l : Nat) (hl : 0 < l) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (k : Nat) (x y : EltK T k) (h : EqK T k x y) : ∀ n, EqK T k (powK T k x n) (powK T k y n)
  | 0 => PushTrans.eqK_trans l hl T hmon k _ _ _ (pow_zero l hl T hmon k x)
      (PushEq.eqK_symm l hl T hmon k _ _ (pow_zero l hl T hmon k y))
  | n + 1 => PushTrans.eqK_trans l hl T hmon k _ _ _ (pow_succ l hl T hmon k x n)
      (PushTrans.eqK_trans l hl T hmon k _ _ _
        (PushK2.mulK_eqK l hl T hmon k x y (powK T k x n) (powK T k y n) h (powK_eqK l hl T hmon k x y h n))
        (PushEq.eqK_symm l hl T hmon k _ _ (pow_succ l hl T hmon k y n)))

end PushPow

#print axioms PushPow.pow_succ
#print axioms PushPow.pow_zero
#print axioms PushPow.powK_eqK
