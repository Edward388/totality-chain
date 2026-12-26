/-
  ym/BandZero — T45, CL1-b3, step 4b, route 3, step 3-5b1g: the ultraviolet bound of the loss without a running coupling.
    z_uni        one bound of the partition function of a box for all coupling parameters 0 ≤ β ≤ G and all orders of truncation
    loss_uni     **the loss on the box k has one bound for all β ≤ G**;  loss_fin: one bound for all boxes k < K and all β ≤ G
    Band0 C s K  the loss on every box k ≥ K is at most C (1 + β)^s, C and s the same for all boxes (open)
    zero_low     **Band0 gives one bound of the loss for all boxes and all β ≤ G**, so for bounded β the infrared part of
                 ym/BandFall starts from a constant that depends on G only
    band_zero    the running coupling bound Band contains Band0 at the pairs (k, β) with β ≥ B + a k
  So for bounded β only large boxes are open.  No group property beyond the Haar measure is used in the first two results, and
  Band0 is expected for U(1) as well.
  Status: Band0 is not proved here.  Lean 4 core only, no axioms.
-/
import ym.BandFall

namespace BandZero

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt SliceKer LatKer BoxKer StepAct TrunProd TrBox LimLe GSeq
open TwistBox (St)
open RadMom (ab ab_nn ab_le)
open ExpProdE (expR)
open ExpRat (cfQ)
open LinkIntegral (pwR)
open GBox
open YMChain (Pos)
open FluxSwap (PF)
open ClosedStep (F0 cm sq cm_mono pf_nb)
open BoxDbl (b2 b2_nn)
open LossFall (Ls ls_mono fq fq_big)
open LossSplit (hq hq_big)
open BandFall (Band ak)

/-- **one bound for all β ≤ G** -/
theorem z_uni (s : St) (F : List (Nat × Nat)) (hF : ∀ z p, ab ratR ratO (TwistBox.sg F z p) ratR.one) (G : Q) (hG : ratO.le ratR.zero G) :
    ∃ M, ratO.le ratR.zero M ∧ ∀ β, ratO.le ratR.zero β → ratO.le β G → ∀ m, ab ratR ratO (PF s F β m) M := by
  have b0 : ratO.le ratR.zero (bA s G) := by
    rw [StartSmall.ba_kk]
    exact ratO.mul_nonneg _ _ hG (StartSmall.kk_nn s)
  obtain ⟨N1, h1⟩ := ZNGBound.expR_unif (bA s G) b0
  refine ⟨_, add_nn _ _ (ExpProdTail.expR_nn ratR ratO cfQ one_nn ExpRat.cfQ_nn N1 _ b0) (add_nn _ _ one_nn one_nn), fun β hβ hl m => ?_⟩
  have w : ratO.le (bA s β) (bA s G) := by
    rw [StartSmall.ba_kk, StartSmall.ba_kk]
    refine UVRec.of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ hl) (StartSmall.kk_nn s)) ?_
    generalize StartSmall.KK s = x
    lib_ring
  show ab ratR ratO (zn s (TwistBox.sg F) β m) _
  rw [zn_int]
  refine int_ab _ _ _ (fun c hc uc => ?_)
  rw [TrBox.ev_sc, zg_val s _ β (od m) c hc uc, e_norm]
  exact ab_le ratR ratO _ _ _ (ab_exp (od m) _ _ (ab_le ratR ratO _ _ _ (act_ab s _ hF β hβ _ (fun z μ => UnitAct.lq_un c _ uc)) w)) (h1 (od m))

theorem s0_ab (z : St) (p : Nat × Nat) : ab ratR ratO (TwistBox.sg F0 z p) ratR.one := TrunProd.ab_self _ one_nn

theorem g_b2 (g : Q) (hg : ratO.le ratR.zero g) : ratO.le ratR.zero (b2 g) := b2_nn g hg

/-- **the loss on one box, for all bounded β** -/
theorem loss_uni (k : Nat) (G : Q) (hG : ratO.le ratR.zero G) : ∃ U, ratO.le ratR.zero U ∧ ∀ g, ratO.le ratR.zero g → ratO.le (b2 g) G → Ls g k U := by
  obtain ⟨M, M0, hM⟩ := z_uni (hq k) F0 s0_ab G hG
  refine ⟨ratR.mul M M, SphPos.sq0 M, fun g hg hl => le_of _ _ (fun m => ?_)⟩
  have z := (pf_nb _ (hq_big k) F0 (b2 g) (b2_nn g hg)).nn m
  have o := zn_low _ (fq_big k) (TwistBox.sg F0) (b2 g) m
  have a := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ (hM (b2 g) (b2_nn g hg) hl m).1) (LimLe.add_nn _ _ M0 z)
  have b := ratO.mul_nonneg _ _ (SphPos.sq0 M) (UVRec.to_sub ratR ratO _ _ o)
  refine UVRec.of_cert ratR ratO _ _ _ (LimLe.add_nn _ _ a b) ?_
  show ratR.add (ratR.mul (ratR.mul M M) (PF (fq k) F0 (b2 g) m)) (ratR.neg (ratR.mul (PF (hq k) F0 (b2 g) m) (PF (hq k) F0 (b2 g) m))) = ratR.add _ (ratR.mul (ratR.mul M M) (ratR.add (PF (fq k) F0 (b2 g) m) (ratR.neg ratR.one)))
  generalize PF (fq k) F0 (b2 g) m = x
  generalize PF (hq k) F0 (b2 g) m = y
  lib_ring

theorem below (K : Nat) : ∀ k, k ≤ K → k = K ∨ k + 1 ≤ K := fun k h => by
  cases h with
  | refl => exact Or.inl rfl
  | step h' => exact Or.inr (Nat.succ_le_succ h')

/-- one bound for finitely many boxes -/
theorem loss_fin (G : Q) (hG : ratO.le ratR.zero G) : ∀ K : Nat, ∃ U, ratO.le ratR.zero U ∧ ∀ k, k + 1 ≤ K → ∀ g, ratO.le ratR.zero g → ratO.le (b2 g) G → Ls g k U
  | 0 => ⟨ratR.zero, ratO.le_refl _, fun k h => absurd h (Nat.not_succ_le_zero k)⟩
  | K + 1 => by
    obtain ⟨U, U0, h⟩ := loss_fin G hG K
    obtain ⟨U', U0', h'⟩ := loss_uni K G hG
    refine ⟨ratR.add U U', LimLe.add_nn _ _ U0 U0', fun k hk g hg hl => ?_⟩
    cases below K k (Nat.le_of_succ_le_succ hk) with
    | inl e =>
      subst e
      exact ls_mono g hg k _ _ (StartSmall.le_r _ _ U0) (h' g hg hl)
    | inr e => exact ls_mono g hg k _ _ (StartSmall.le_l _ _ U0') (h k e g hg hl)

/-- **the loss is at most a power of β, uniformly in the box (open)** -/
def Band0 (C : Q) (s K : Nat) : Prop := ∀ g : Q, ratO.le ratR.zero g → ∀ k, K ≤ k → Ls g k (ratR.mul C (pwR ratR (ratR.add ratR.one (b2 g)) s))

/-- **one bound for all boxes and all bounded β** -/
theorem zero_low (C : Q) (s K : Nat) (hC : ratO.le ratR.zero C) (V : Band0 C s K) (G : Q) (hG : ratO.le ratR.zero G) :
    ∃ U, ratO.le ratR.zero U ∧ ∀ g, ratO.le ratR.zero g → ratO.le (b2 g) G → ∀ k, Ls g k U := by
  obtain ⟨U, U0, h⟩ := loss_fin G hG K
  have o1 := LimLe.add_nn _ _ one_nn hG
  have P0 := ratO.mul_nonneg _ _ hC (TwistGrow.pw_nn (ratR.add ratR.one G) o1 s)
  refine ⟨ratR.add U (ratR.mul C (pwR ratR (ratR.add ratR.one G) s)), LimLe.add_nn _ _ U0 P0, fun g hg hl k => ?_⟩
  cases Nat.lt_or_ge k K with
  | inl a => exact ls_mono g hg k _ _ (StartSmall.le_l _ _ P0) (h k a g hg hl)
  | inr a =>
    have e : ratO.le (ratR.add ratR.one (b2 g)) (ratR.add ratR.one G) := UVRec.of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ hl) (by lib_ring)
    have p := UVRec.to_sub ratR ratO _ _ (TwistGrow.pw_up _ _ (LimLe.add_nn _ _ one_nn (b2_nn g hg)) e s)
    refine ls_mono g hg k _ _ (ratO.le_trans _ _ _ ?_ (StartSmall.le_r _ _ U0)) (V g hg k a)
    refine UVRec.of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ hC p) ?_
    generalize pwR ratR (ratR.add ratR.one (b2 g)) s = y
    generalize pwR ratR (ratR.add ratR.one G) s = z
    lib_ring

/-- **the running coupling bound contains the bound without running** -/
theorem band_zero (a C B : Q) (s K : Nat) (ha : ratO.le ratR.zero a) (hC : ratO.le ratR.zero C) (hB : ratO.le ratR.zero B) (V : Band a C s B K)
    (g : Q) (hg : ratO.le ratR.zero g) (k : Nat) (hk : K ≤ k) (h : ratO.le (ratR.add B (ak a k)) (b2 g)) :
    Ls g k (ratR.mul C (pwR ratR (ratR.add ratR.one (b2 g)) s)) := by
  have q0 : ratO.le ratR.zero (ak a k) := ratO.mul_nonneg _ _ (B2Box.cN_nn ratR ratO one_nn k) ha
  have h' := UVRec.to_sub ratR ratO _ _ h
  have b1 : ratO.le B (ratR.add (b2 g) (ratR.neg (ak a k))) := by
    refine UVRec.of_cert ratR ratO _ _ _ h' ?_
    generalize ak a k = q
    lib_ring
  have e : b2 g = ratR.add (ratR.add (b2 g) (ratR.neg (ak a k))) (ak a k) := by
    generalize ak a k = q
    generalize b2 g = y
    lib_ring
  have b2' : ratO.le (ratR.add (b2 g) (ratR.neg (ak a k))) (ratR.add ratR.one (b2 g)) := by
    refine UVRec.of_cert ratR ratO _ _ _ (LimLe.add_nn _ _ one_nn q0) ?_
    generalize ak a k = q
    lib_ring
  have p := UVRec.to_sub ratR ratO _ _ (TwistGrow.pw_up _ _ (ratO.le_trans _ _ _ hB b1) b2' s)
  refine ls_mono g hg k _ _ ?_ (V g hg k hk _ b1 e)
  refine UVRec.of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ hC p) ?_
  generalize pwR ratR (ratR.add (b2 g) (ratR.neg (ak a k))) s = y
  generalize pwR ratR (ratR.add ratR.one (b2 g)) s = z
  lib_ring

end BandZero

#print axioms BandZero.z_uni
#print axioms BandZero.loss_uni
#print axioms BandZero.loss_fin
#print axioms BandZero.zero_low
#print axioms BandZero.band_zero
