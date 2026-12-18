/-
  ym/LatRatio — T45C-g5 step g5-9c (iv): the Wilson expectation Z_N(F)/Z_N(1) of stmt/clay/WilsonG (one exponential of
  the whole Wilson sum, truncated at order N) and the expectation with the product of the truncated plaquette weights
  (ym/BoxComp.Ew with the full mask) have the same limit: for a fixed box and every e > 0 they differ by at most e for
  all large N, at strong coupling.  The box comparison of ym/BoxComp therefore passes to the Wilson expectations.
    inv_le        c ≤ W, c i = 1, W p = 1 ⇒ p ≤ i
    ratio_close   the perturbation bound for a quotient
    allT_tr       the two ways to write the full mask
    lat_Ew        **the two expectations are close**
  Lean 4 core only, no axioms.
-/
import ym.BoxComp
import ym.ZLowN
import ym.ZNGBound
import ym.RNonnegOf

namespace LatRatio

open YMChain hiding Site sites up planes tsh
open Closure Factor Seeds Reach Indep Poly HaarE HaarPolyE DupAlgHE LibRat LibRing Open.YangMills Open.YangMillsC
  Open.YangMillsC.Lem Open.YangMillsC.RatORing TorusDeg WilsonMatch GapWilson GapWilsonZ BoxProd BoxComp ApproxCS

theorem inv_le (c i W p : Q) (hi : ratR.mul c i = ratR.one) (hp : ratR.mul W p = ratR.one) (hi0 : ratO.le ratR.zero i)
    (hp0 : ratO.le ratR.zero p) (h : ratO.le c W) : ratO.le p i := by
  have e : ratR.mul (ratR.mul i p) (ratR.add W (ratR.neg c)) =
      ratR.add (ratR.mul i (ratR.mul W p)) (ratR.neg (ratR.mul (ratR.mul c i) p)) := by lib_ring
  rw [hp, hi] at e
  exact RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ (by rw [e]; lib_ring)
    (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ hi0 hp0) (TMZ.nn_sub_of_le ratR ratO _ _ h)))

theorem abs_pos (i q : Q) (hq : ratO.le ratR.zero q) (h : ratO.le q i) : TMZ.AbsLe ratR ratO i q :=
  ⟨TMZ.nn_add ratR ratO _ _ (ratO.le_trans _ _ _ hq h) hq, TMZ.nn_sub_of_le ratR ratO _ _ h⟩

/-- **perturbation of a quotient** -/
theorem ratio_close (c i M T WF W1 ZF Z1 p q : Q) (hi : ratR.mul c i = ratR.one) (hi0 : ratO.le ratR.zero i)
    (hW : ratO.le c W1) (hZ : ratO.le c Z1) (hT0 : ratO.le ratR.zero T) (hM0 : ratO.le ratR.zero M)
    (hM : TMZ.AbsLe ratR ratO M WF)
    (h1 : TMZ.AbsLe ratR ratO T (ratR.add Z1 (ratR.neg W1))) (hF : TMZ.AbsLe ratR ratO T (ratR.add WF (ratR.neg ZF)))
    (hp : ratR.mul W1 p = ratR.one) (hq : ratR.mul Z1 q = ratR.one) (hp0 : ratO.le ratR.zero p) (hq0 : ratO.le ratR.zero q) :
    TMZ.AbsLe ratR ratO (ratR.mul (ratR.add (ratR.mul i (ratR.mul M i)) i) T)
      (ratR.add (ratR.mul WF p) (ratR.neg (ratR.mul ZF q))) := by
  have ap := abs_pos i p hp0 (inv_le c i W1 p hi hp hi0 hp0 hW)
  have aq := abs_pos i q hq0 (inv_le c i Z1 q hi hq hi0 hq0 hZ)
  have a1 := TMZ.abs_mul ratR ratO _ _ _ _ (TMZ.abs_mul ratR ratO _ _ _ _ hM ap hi0) h1 hT0
  have a2 := TMZ.abs_mul ratR ratO _ _ _ _ aq a1 (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ hM0 hi0) hT0)
  have a3 := TMZ.abs_mul ratR ratO _ _ _ _ aq hF hT0
  have a4 := TMZ.abs_add ratR ratO _ _ _ _ a2 a3
  have e : ratR.add (ratR.mul q (ratR.mul (ratR.mul WF p) (ratR.add Z1 (ratR.neg W1)))) (ratR.mul q (ratR.add WF (ratR.neg ZF))) =
      ratR.add (ratR.add (ratR.mul (ratR.mul WF p) (ratR.mul Z1 q)) (ratR.neg (ratR.mul (ratR.mul WF q) (ratR.mul W1 p))))
        (ratR.mul q (ratR.add WF (ratR.neg ZF))) := by lib_ring
  rw [hp, hq] at e
  exact CombineGap.abs_eq ratR ratO _ _ _ _ (by lib_ring) (by rw [e]; lib_ring) a4

theorem allT_tr : ∀ n, ProdBridgeE.allT n = AreaUpper.tr n
  | 0 => rfl
  | n + 1 => congrArg (fun l => true :: l) (allT_tr n)

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
set_option maxHeartbeats 1000000 in
/-- **the Wilson expectation and the product expectation of one box are close at large order** -/
theorem lat_Ew (hN : 0 < G.N) (H : Nat) (hL : 0 < nLinks H) (P : Nat) (hP : (plaqL H).length = P + 1) (β : Q)
    (hβ : ratPos.nn β) (mf : Nat → Q) (ms : Q)
    (hmε : ∀ N, ratR.add (mf N) (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1)) = ratR.one)
    (hms : ratO.le ratR.zero ms) (hmsN : ∀ N, ratO.le ms (mf N))
    (c τ : Q) (hc : ratO.le ratR.zero c) (hc0 : c ≠ ratR.zero) (hτ : ratPos.nn τ) (hτ0 : τ ≠ ratR.zero)
    (hcτ : ratO.le (ratR.add c τ) (LinkIntegral.pwR ratR ms (plaqL H).length))
    (F : MP) (hF : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) ratR.one F) (e : Q) (he : ratPos.nn e) (he0 : e ≠ ratR.zero) :
    ∃ N0, ∀ N, N0 ≤ N → TMZ.AbsLe ratR ratO e
      (ratR.add (latSeqG G h H β F N) (ratR.neg (Ew G h hh H β N (full H) F))) := by
  have hβ' : ratO.le ratR.zero β := nn_of_eq (by unfold sub; lib_ring) hβ
  obtain ⟨i, ei⟩ : ∃ i : Q, i = invQ c := ⟨_, rfl⟩
  have hi : ratR.mul c i = ratR.one := by rw [ei]; exact mul_invQ _ hc0
  have hi0 : ratO.le ratR.zero i := by rw [ei]; exact PlaqW.inv_nn _ hc hc0
  obtain ⟨M, hM0, hM⟩ := ZNGBound.zng_bound G h hh hN H β hβ
  have hK : ratO.le ratR.zero (ratR.add (ratR.mul i (ratR.mul M i)) i) :=
    TMZ.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ hi0 (ratO.mul_nonneg _ _ hM0 hi0)) hi0
  have hKn : ratPos.nn (ratR.add (ratR.mul i (ratR.mul M i)) i) := nn_of_eq (by unfold sub; lib_ring) hK
  obtain ⟨δ, hδ, hδ0, hKδ, _⟩ := RNonnegOf.pick_delta _ e hKn he he0
  have hδ' : ratO.le ratR.zero δ := nn_of_eq (by unfold sub; lib_ring) hδ
  obtain ⟨N1, hN1⟩ := TruncErr.T_small β δ hβ hδ hδ0 P
  obtain ⟨N2, hN2⟩ := ZLowN.z_eventually G h hh hN H hL P hP β hβ mf ms hmε hms hmsN c τ hτ hτ0 hcτ
  refine ⟨N1 + N2, fun N hNN => ?_⟩
  obtain ⟨j1, e1⟩ := ZNGCauchy.le_dest (Nat.le_trans (Nat.le_add_right N1 N2) hNN)
  obtain ⟨j2, e2⟩ := ZNGCauchy.le_dest (Nat.le_trans (Nat.le_add_left N2 N1) hNN)
  have hT := hN1 j1
  rw [e1, ← hP] at hT
  have hW := hN2 j2
  rw [e2] at hW
  have b1 : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) ratR.one (mpC ratR.one) := bd_one G h hh (nLinks H)
  have hT' : ratO.le ratR.zero (ratR.add δ (ratR.neg (ratR.add (ExpProdE.prodR ratR ExpRat.cfQ N (fun _ => β) (plaqL H).length)
      (ratR.neg (ExpProdE.expR ratR ExpRat.cfQ N (ExpProdE.sumR ratR (fun _ => β) (plaqL H).length)))))) :=
    TMZ.nn_sub_of_le ratR ratO _ _ (show ratO.le _ δ from hT)
  have d1 := TMZ.abs_mono ratR ratO _ δ _ (neg_swap _ _ _ (d_bd G h hh H hN hL β hβ' N _ b1)) hT'
  have dF := TMZ.abs_mono ratR ratO _ δ _ (d_bd G h hh H hN hL β hβ' N _ hF) hT'
  have hlow := Z1Low.z1_low ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) one_nn (wpF G H)
    (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1) (mf N)
    (fun i => (bd_wpF G h hh H hN i).1) (fun i => (bd_wpF G h hh H hN i).2) (aT_nn β hβ') (hmε N)
    (ratO.le_trans _ _ _ hms (hmsN N)) (ProdBridgeE.allT (plaqL H).length)
  have hlow2 := GapWilsonN.le_rw_left _ _ _ (congrArg (LinkIntegral.pwR ratR (mf N)) (GapWilsonN.cnt_allT _)) hlow
  have hcms : ratO.le c (LinkIntegral.pwR ratR ms (plaqL H).length) := by
    have a := ratO.add_le_add _ _ _ _ (ratO.le_refl c) (show ratO.le ratR.zero τ from nn_of_eq (by unfold sub; lib_ring) hτ)
    rw [DetChain.add_zero'] at a
    exact ratO.le_trans _ _ _ a hcτ
  have hZ := ratO.le_trans _ _ _ hcms (ratO.le_trans _ _ _
    (GapWilsonLim.pw_mono' ratR ratO one_nn ms (mf N) hms (hmsN N) (plaqL H).length) hlow2)
  have hMF := hM F ratR.one one_nn hF N
  have hMF' : TMZ.AbsLe ratR ratO M (ZNG G h H β F N) := by
    generalize ZNG G h H β F N = z at hMF ⊢
    exact ⟨nn_of_eq (by unfold sub; lib_ring) hMF.2, nn_of_eq (by unfold sub; lib_ring) hMF.1⟩
  have ef : full H = ProdBridgeE.allT (plaqL H).length := by
    unfold full
    rw [PV_len, allT_tr]
  have ne : ∀ W : Q, ratO.le c W → W ≠ ratR.zero := fun W hcW e0 => by
    rw [e0] at hcW
    exact hc0 (ratO.le_antisymm _ _ hcW hc)
  have ps : ∀ W : Q, ratO.le c W → ratO.le ratR.zero (invQ W) := fun W hcW =>
    PlaqW.inv_nn _ (ratO.le_trans _ _ _ hc hcW) (ne W hcW)
  unfold Ew
  rw [ef]
  have r := ratio_close c i M δ _ _ _ _ _ _ hi hi0 hW hZ hδ' hM0 hMF' d1 dF (mul_invQ _ (ne _ hW)) (mul_invQ _ (ne _ hZ))
    (ps _ hW) (ps _ hZ)
  exact TMZ.abs_mono ratR ratO _ e _ r (TMZ.nn_sub_of_le ratR ratO _ _ hKδ)

end

end LatRatio

#print axioms LatRatio.inv_le
#print axioms LatRatio.ratio_close
#print axioms LatRatio.allT_tr
#print axioms LatRatio.lat_Ew
