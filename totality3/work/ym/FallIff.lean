/-
  ym/FallIff — T45, CL1-b3, step 4b, route 3, step 3-5b1g: the law of ym/LossFall is not stronger than the condition it is used for.
    one_sym      One on the box n gives Start on the symmetric box with all sides 32 times larger
    late_loss    **so the loss is at most 1.01 on every symmetric box from there on**, by the closed cycle of ym/ClosedCyc
    fall_back    **OneCell gives Fall κ p for κ = 7/1000 and every p**
    fall_iff     Fall (7/1000) p and OneCell are equivalent, for every p;  fall_any: Fall κ p for some κ > 0 and some p gives it
                 for κ = 7/1000 and every p
  Why this check: a condition on every bound u of the loss could be false because of poor bounds (as an earlier form of
  LossGap.FourGap was).  Fall is not of this kind: it holds as soon as OneCell does.
  Status: OneCell is not proved here.  Lean 4 core only, no axioms.
-/
import ym.LossSide

namespace FallIff

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing LimLe GSeq BoxDbl SideLim FluxSwap ClosedStep ClosedCyc ClosedWide ClosedLoss ClosedOne
open TwistBox (St)
open YMChain (Pos)
open LinkIntegral (pwR)
open LossFall (Ls Fall FAt)

/-- **the symmetric box after five doublings** -/
theorem one_sym (g : Q) (hg : ratO.le ratR.zero g) (n : Nat) (h : One g n) : Start g (dn n 5, dn n 5, dn n 5, dn n 5) := by
  have hr := one_loss g n h
  have k := it_eq n 5
  generalize (n, n, n, n) = r at hr k
  generalize ClosedCyc.dn n 5 = p at k ⊢
  have h1 := cycz g hg r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l0_le (loss_sta g hg r hr) z1 z2 ClosedLoss.w3 ClosedLoss.w4
  have h2 := cyc4 g hg (it r 1) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 ClosedLoss.w5 ClosedLoss.w6 ClosedLoss.w7 ClosedLoss.w8
  have h3 := cyc4 g hg (it r 2) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h2 ClosedLoss.w9 ClosedLoss.w10 ClosedLoss.w11 ClosedLoss.w12
  have h4 := cyc4 g hg (it r 3) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h3 ClosedLoss.w13 ClosedLoss.w14 ClosedLoss.w15 ClosedLoss.w16
  have h5 := cyc4 g hg (it r 4) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h4 ClosedLoss.w17 ClosedLoss.w18 ClosedLoss.w19 ClosedLoss.w20
  have k5 : d4 (it r 4) = (p, p, p, p) := k
  rw [k5] at h5
  exact weak g hg (p, p, p, p) _ _ _ _ h5 (ld _ _ rfl) (ld _ _ rfl) (ld _ _ rfl) (ld _ _ rfl) (ld _ _ rfl) (ld _ _ rfl) (ld _ _ rfl) (ld _ _ rfl)

theorem ex_add (a : Nat) : ∀ b, a ≤ b → ∃ i, b = a + i := fun b h => by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨i, e⟩ := ih
    exact ⟨i + 1, congrArg Nat.succ e⟩

/-- **the loss is at most 1.01 on all larger symmetric boxes** -/
theorem late_loss (g : Q) (hg : ratO.le ratR.zero g) (K n : Nat) (hn : sd n = 2 ^ K) (h : One g n) (k : Nat) (hk : K + 5 ≤ k) : Ls g (k + 1) (l 10100) := by
  obtain ⟨i, rfl⟩ := ex_add (K + 5) k hk
  have s := all_box g hg _ (one_sym g hg n h) (i + 3)
  rw [it_eq] at s
  obtain ⟨q1, q2⟩ := LossSide.dbl_eq (dn (dn n 5) (i + 2)) (K + 5 + i) (sd_pow (dn n 5) (K + 5) (sd_pow n K hn 5) (i + 2))
  unfold Ls
  rw [q1, q2]
  exact s.l0

theorem pw_one (u : Q) (h : ratO.le ratR.one u) : ∀ p, ratO.le ratR.one (pwR ratR u p)
  | 0 => ratO.le_refl _
  | p + 1 => by
    have a := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ (pw_one u h p)) (nn_ge _ h)
    show ratO.le ratR.one (ratR.mul (pwR ratR u p) u)
    refine UVRec.of_cert ratR ratO _ _ _ (LimLe.add_nn _ _ a (UVRec.to_sub ratR ratO _ _ h)) ?_
    generalize pwR ratR u p = w
    lib_ring

/-- **the condition gives the law** -/
theorem fall_back (p : Nat) (O : OneCell) : Fall (l 70) p := fun g hg => by
  obtain ⟨K, n, hn, h⟩ := O g hg
  refine ⟨K + 5, fun k hk u d hu hd hdu _ => ?_⟩
  refine LossFall.ls_mono g hg (k + 1) (l 10100) _ ?_ (late_loss g hg K n hn h k hk)
  have o : ratO.le ratR.one (l 10170) := le_dec .o (.l 10170) (by decide +kernel)
  have w := pw_one u (ratO.le_trans _ _ _ o hu) p
  have e : ratO.le (ratR.add (l 10100) (l 70)) (l 10170) := le_dec (.add (.l 10100) (.l 70)) (.l 10170) (by decide +kernel)
  have a := LimLe.add_nn _ _ (UVRec.to_sub ratR ratO _ _ hu) (UVRec.to_sub ratR ratO _ _ hdu)
  have b := LimLe.add_nn _ _ (ratO.mul_nonneg _ _ hd (UVRec.to_sub ratR ratO _ _ w)) (UVRec.to_sub ratR ratO _ _ e)
  refine UVRec.of_cert ratR ratO _ _ _ (LimLe.add_nn _ _ a b) ?_
  generalize pwR ratR u p = q
  generalize l 10100 = x
  generalize l 70 = y
  generalize l 10170 = z
  lib_ring

theorem pos_of (x y : Q) (h0 : ratO.le ratR.zero x) (h : ratO.le ratR.one (ratR.mul x y)) : Pos ratR ratO x := ⟨h0, fun e => by
  subst e
  exact one_pos.2 (ratO.le_antisymm _ _ (ratO.le_trans _ _ _ h (R2aAbs.leq ratR ratO _ _ (by lib_ring))) one_nn)⟩

theorem k_pos : Pos ratR ratO (l 70) :=
  pos_of (l 70) (ratR.mul (ratR.mul (l 50000) (l 50000)) (ratR.mul (l 50000) (l 50000))) (le_dec .z (.l 70) (by decide +kernel))
    (le_dec .o (.mul (.l 70) (.mul (.mul (.l 50000) (.l 50000)) (.mul (.l 50000) (.l 50000)))) (by decide +kernel))

/-- **the law and the condition are equivalent** -/
theorem fall_iff (p : Nat) : Fall (l 70) p ↔ OneCell := ⟨LossFall.one_fall (l 70) p k_pos, fall_back p⟩

theorem fall_any (κ : Q) (p q : Nat) (hκ : Pos ratR ratO κ) (F : Fall κ p) : Fall (l 70) q := fall_back q (LossFall.one_fall κ p hκ F)

end FallIff

#print axioms FallIff.one_sym
#print axioms FallIff.late_loss
#print axioms FallIff.fall_back
#print axioms FallIff.fall_iff
#print axioms FallIff.fall_any
