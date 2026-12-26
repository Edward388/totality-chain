/-
  ym/LossFall — T45, CL1-b3, step 4b, route 3, step 3-5b1g: OneCell from one law, the fall of the loss without flux.
  The boxes are h_k = (T/2, L, L, L) and f_k = (T, L, L, L) with T = L = 2^(k+2); the loss is Z0(h_k)² / Z0(f_k).
    Ls g k u     the loss on the boxes k is at most u, written without division, in the limit of the order of truncation
    ls_base      it is finite on every box
    Fall κ p     **the law: from some k on (it may depend on the coupling), a loss at most u, u ≥ 1.017, is followed by a loss at
                 most u − d for every d with d u^p ≤ κ**
    fall_reach   for every κ > 0 and every p the loss 1.017 is reached after finitely many doublings
    one_fall     **Fall κ p gives OneCell**
  So the two open cells of ym/LossThree can be replaced by this single law, without any flux.  Why it is plausible (an estimate,
  not used here): at weak coupling the loss is a constant times a power of the coupling at the scale L, which falls a little at
  each doubling for SU(2); for U(1) it does not fall, so the law must fail there and its proof has to use the group.
  Status: Fall is not proved here.  It contains the gap of the zero flux sector.  Lean 4 core only, no axioms.
-/
import ym.LossSplit

namespace LossFall

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing LimLe GSeq BoxDbl SideLim FluxSwap ClosedStep ClosedCyc ClosedOne StartSmall
open TwistBox (St)
open SU2Char (cN)
open YMChain (Pos)
open LinkIntegral (pwR)
open LossSplit (hq hq_eq hq_big hb fb fb_big)

def fq (k : Nat) : St := (2 ^ (k + 2), 2 ^ (k + 2), 2 ^ (k + 2), 2 ^ (k + 2))

theorem fq_big (k : Nat) : Big (fq k) := by
  obtain ⟨n, e, _⟩ := hq_eq k
  unfold fq
  rw [← e]
  exact fb_big n

/-- the loss on the boxes k is at most u -/
def Ls (g : Q) (k : Nat) (u : Q) : Prop := Le (sq (PF (hq k) F0 (b2 g))) (cm u (PF (fq k) F0 (b2 g)))

theorem ls_mono (g : Q) (hg : ratO.le ratR.zero g) (k : Nat) (u u' : Q) (h : ratO.le u u') (f : Ls g k u) : Ls g k u' :=
  le_tran _ _ _ f (cm_mono _ _ h _ (pf_nb _ (fq_big k) F0 (b2 g) (b2_nn g hg)))

/-- the loss is finite -/
theorem ls_base (g : Q) (hg : ratO.le ratR.zero g) (k : Nat) : ∃ u, ratO.le ratR.zero u ∧ Ls g k u := by
  have z := pf_nb _ (hq_big k) F0 (b2 g) (b2_nn g hg)
  obtain ⟨M, M0, hM⟩ := z.bd
  refine ⟨ratR.mul M M, SphPos.sq0 M, le_of _ _ (fun m => ?_)⟩
  have o := zn_low _ (fq_big k) (TwistBox.sg F0) (b2 g) m
  have a := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ (hM m).1) (LimLe.add_nn _ _ M0 (z.nn m))
  have b := ratO.mul_nonneg _ _ (SphPos.sq0 M) (UVRec.to_sub ratR ratO _ _ o)
  refine UVRec.of_cert ratR ratO _ _ _ (LimLe.add_nn _ _ a b) ?_
  show ratR.add (ratR.mul (ratR.mul M M) (PF (fq k) F0 (b2 g) m)) (ratR.neg (ratR.mul (PF (hq k) F0 (b2 g) m) (PF (hq k) F0 (b2 g) m))) = ratR.add _ (ratR.mul (ratR.mul M M) (ratR.add (PF (fq k) F0 (b2 g) m) (ratR.neg ratR.one)))
  generalize PF (fq k) F0 (b2 g) m = x
  generalize PF (hq k) F0 (b2 g) m = y
  lib_ring

/-- the level at which ym/ClosedOne takes over -/
theorem lv_nn : ratO.le ratR.zero (l 10170) := le_dec .z (.l 10170) (by decide +kernel)

/-- the law at one coupling from the box k0 on -/
def FAt (κ : Q) (p : Nat) (g : Q) (k0 : Nat) : Prop := ∀ k, k0 ≤ k → ∀ u d : Q, ratO.le (l 10170) u → ratO.le ratR.zero d →
  ratO.le (ratR.mul d (pwR ratR u p)) κ → Ls g k u → Ls g (k + 1) (ratR.add u (ratR.neg d))
/-- **the fall of the loss without flux (open)** -/
def Fall (κ : Q) (p : Nat) : Prop := ∀ g : Q, ratO.le ratR.zero g → ∃ k0, FAt κ p g k0

theorem fall_grow (κ : Q) (p : Nat) (g : Q) (hg : ratO.le ratR.zero g) (k0 : Nat) (F : FAt κ p g k0) (u d : Q) (hd : ratO.le ratR.zero d)
    (h : ratO.le (ratR.mul d (pwR ratR u p)) κ) (f : Ls g k0 u) :
    ∀ n, (∃ k, Ls g k (l 10170)) ∨ Ls g (k0 + n) (ratR.add u (ratR.neg (ratR.mul (cN ratR n) d)))
  | 0 => Or.inr (ls_mono g hg k0 u _ (R2aAbs.leq ratR ratO _ _ (by
    show u = ratR.add u (ratR.neg (ratR.mul ratR.zero d))
    lib_ring)) f)
  | n + 1 => by
    cases fall_grow κ p g hg k0 F u d hd h f n with
    | inl a => exact Or.inl a
    | inr a =>
      cases ratO.le_total (l 10170) (ratR.add u (ratR.neg (ratR.mul (cN ratR n) d))) with
      | inr b => exact Or.inl ⟨k0 + n, ls_mono g hg _ _ _ b a⟩
      | inl b =>
        have x0 := ratO.mul_nonneg _ _ (B2Box.cN_nn ratR ratO one_nn n) hd
        have v0 := ratO.le_trans _ _ _ lv_nn b
        have vu : ratO.le (ratR.add u (ratR.neg (ratR.mul (cN ratR n) d))) u := by
          refine UVRec.of_cert ratR ratO _ _ _ x0 ?_
          generalize ratR.mul (cN ratR n) d = q
          lib_ring
        have m := ratO.mul_nonneg _ _ hd (UVRec.to_sub ratR ratO _ _ (TwistGrow.pw_up _ _ v0 vu p))
        have hv : ratO.le (ratR.mul d (pwR ratR (ratR.add u (ratR.neg (ratR.mul (cN ratR n) d))) p)) κ := by
          refine ratO.le_trans _ _ _ (UVRec.of_cert ratR ratO _ _ _ m ?_) h
          generalize pwR ratR (ratR.add u (ratR.neg (ratR.mul (cN ratR n) d))) p = q
          generalize pwR ratR u p = w
          lib_ring
        refine Or.inr (ls_mono g hg (k0 + n + 1) _ _ (R2aAbs.leq ratR ratO _ _ ?_) (F (k0 + n) (Nat.le_add_right k0 n) _ d b hd hv a))
        show ratR.add (ratR.add u (ratR.neg (ratR.mul (cN ratR n) d))) (ratR.neg d) = ratR.add u (ratR.neg (ratR.mul (ratR.add ratR.one (cN ratR n)) d))
        generalize cN ratR n = q
        lib_ring

/-- **the level 1.017 is reached at every coupling** -/
theorem fall_reach (κ : Q) (p : Nat) (hκ : Pos ratR ratO κ) (g : Q) (hg : ratO.le ratR.zero g) (k0 : Nat) (F : FAt κ p g k0) : ∃ k, Ls g k (l 10170) := by
  obtain ⟨u, hu, f⟩ := ls_base g hg k0
  have w0 := TwistGrow.pw_nn u hu p
  obtain ⟨e, he, e1⟩ := part (ratR.add ratR.one (pwR ratR u p)) κ (pos_add _ _ one_pos w0) hκ
  have h : ratO.le (ratR.mul e (pwR ratR u p)) κ := by
    refine UVRec.of_cert ratR ratO _ _ _ he.1 ?_
    rw [← e1]
    generalize pwR ratR u p = w
    lib_ring
  obtain ⟨n, hn⟩ := UpperRat.harchQ e u he.1 he.2
  cases fall_grow κ p g hg k0 F u e he.1 h f n with
  | inl a => exact a
  | inr a =>
    refine ⟨k0 + n, ls_mono g hg _ _ _ (ratO.le_trans _ _ _ ?_ lv_nn) a⟩
    cases ratO.le_total (ratR.mul (cN ratR n) e) u with
    | inl b => exact absurd b hn
    | inr b =>
      refine UVRec.of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ b) ?_
      generalize ratR.mul (cN ratR n) e = q
      lib_ring

/-- **the law gives OneCell** -/
theorem one_fall (κ : Q) (p : Nat) (hκ : Pos ratR ratO κ) (F : Fall κ p) : OneCell := fun g hg => by
  obtain ⟨k0, h⟩ := F g hg
  obtain ⟨k, f⟩ := fall_reach κ p hκ g hg k0 h
  obtain ⟨n, e, b⟩ := hq_eq k
  refine ⟨k + 2, n, e, ?_⟩
  have f1 := f
  unfold Ls fq at f1
  rw [b, ← e] at f1
  exact f1

end LossFall

#print axioms LossFall.ls_base
#print axioms LossFall.fall_grow
#print axioms LossFall.fall_reach
#print axioms LossFall.one_fall
