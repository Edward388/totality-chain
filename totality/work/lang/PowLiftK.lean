/-
  lang/PowLiftK — on O_(Q̄_l)/l^(k+2): if x ≡ y modulo l^(k+1) then x^l ≡ y^l modulo l^(k+2) (LGL P2d-3, K7c; the
  sharp map x ↦ lim x_n^(l^n) of the tilt). Carrying both elements to a common level, carrying modulo l^(k+2) and
  modulo l^(k+1) agree modulo l^(k+1) (lang/PushKCompat), lang/PowLift.pow_lift_l raises the congruence of the
  carried representatives to l^(k+2), and carrying respects powers (lang/FrobLayer.push_pow)        (powK_lift).
    powK_lift
  Lean 4 core plus lang/PowLift, lang/RedK; proofs by hand, no axioms.
-/
import lang.PowLift
import lang.RedK

namespace PowLiftK

open LibInt (intR)
open NumField (ZP)
open GalFin (powZ)
open AlgClos (Tower pushTo EltK EqK powK)

/-- **x ≡ y modulo l^(k+1) gives x^l ≡ y^l modulo l^(k+2) (l = n + 1).** -/
theorem powK_lift (n : Nat) (T : Tower (n + 1)) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (k : Nat) (x y : EltK T (k + 1 + 1)) (h : EqK T (k + 1) (RedK.red T (k + 1) 1 x) (RedK.red T (k + 1) 1 y)) :
    EqK T (k + 1 + 1) (powK T (k + 1 + 1) x (n + 1)) (powK T (k + 1 + 1) y (n + 1)) := by
  have hl : 0 < n + 1 := Nat.succ_pos n
  obtain ⟨d, e, hle0, hw0⟩ := h
  refine ⟨d, e, hle0, ?_⟩
  have hle : x.lev + d = y.lev + e := hle0
  have hw : GalRepW.EqW (T.h (x.lev + d)) (Int.ofNat ((n + 1) ^ (k + 1))) (pushTo T (k + 1) x.lev d x.a)
      (pushTo T (k + 1) y.lev e y.a) := hw0
  obtain ⟨g, hg⟩ := hmon (x.lev + d)
  have hp1 := SeqComp.pow_pos' (n + 1) hl (k + 1)
  have hp2 := SeqComp.pow_pos' (n + 1) hl (k + 1 + 1)
  have c1 := PushKCompat.push_k_compat (n + 1) hl T hmon (k + 1) 1 x.lev x.a d
  have c2 := PushKCompat.push_k_compat (n + 1) hl T hmon (k + 1) 1 y.lev y.a e
  have p1 := FrobLayer.push_pow (n + 1) hl T hmon (k + 1 + 1) x.lev d x.a (n + 1)
  have p2 := FrobLayer.push_pow (n + 1) hl T hmon (k + 1 + 1) y.lev e y.a (n + 1)
  rw [← hle] at c2 p2
  rw [hg] at hw c1 c2 p1 p2
  have mid := PushTrans.eqw_trans_l g _ _ _ _ hp1 c1
    (PushTrans.eqw_trans_l g _ _ _ _ hp1 hw (PushEq.eqw_symm_l g _ _ _ hp1 c2))
  have L := PowLift.pow_lift_l g _ _ n k hp1 mid
  show GalRepW.EqW (T.h (x.lev + d)) _ (pushTo T (k + 1 + 1) x.lev d (powZ x.a (n + 1)))
    (pushTo T (k + 1 + 1) y.lev e (powZ y.a (n + 1)))
  rw [hg]
  exact PushTrans.eqw_trans_l g _ _ _ _ hp2 p1
    (PushTrans.eqw_trans_l g _ _ _ _ hp2 L (PushEq.eqw_symm_l g _ _ _ hp2 p2))

end PowLiftK

#print axioms PowLiftK.powK_lift
