/-
  ym/GapWilsonLimG — T45C-g5 step 9 (route (2)): strong-coupling clustering of the Wilson integrals Z_N for two general
  observables (|Up|, |Uq| ≤ 1 certified, supported on disjoint link masks p, q with the ball of radius R around p
  missing q), uniformly in the truncation order: for every ε > 0 there is N0 such that for all N ≥ N0
      |2 (Z_N(Up Uq) Z_N(1) − Z_N(Up) Z_N(Uq))| ≤ (B_* + ε) Z_N(1)²,   B_* = 4 κ_*^{2s} (1 + y)^s u^R
  (the plaquette case is ym/GapWilsonLim.gap_wilson_lim; the proof is the same, with ym/GapWilsonG.gap_wilsonNG).
    gap_wilson_limG   the statement above
  Lean 4 core only, no axioms.
-/
import ym.GapWilsonLim
import ym.GapWilsonG

namespace GapWilsonLimG

open YMChain hiding Site sites up planes tsh
open Closure Factor Seeds Degree Reach Indep Poly HaarE HaarPolyE DupAlgHE LibRat Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing GapWilson GapWilsonZ TorusFar TorusDeg TorusSh TorusSites WilsonMatch
open GapWilsonLim

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **strong-coupling clustering of two general observables, uniformly in the truncation order** -/
theorem gap_wilson_limG (hN : 0 < G.N) (H0 : Nat) (hL : 0 < nLinks H0) (P : Nat) (hP : (plaqL H0).length = P + 1)
    (β : Q) (hβ : ratO.le ratR.zero β)
    (p q : List Nat) (hpL : p.length = nLinks H0) (hqL : q.length = nLinks H0) (hpq : disjN p q)
    (Up Uq : MP) (bp : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) ratR.one Up)
    (bq : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) ratR.one Uq)
    (hUp : depOn (p.map nzb) ((HaarGenE.haarGen G h hh (nLinks H0)).ev Up))
    (hUq : depOn (q.map nzb) ((HaarGenE.haarGen G h hh (nLinks H0)).ev Uq))
    (mf κf : Nat → Q) (u x y ms κs : Q) (Rr : Nat)
    (hmε : ∀ N, ratR.add (mf N) (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1)) = ratR.one)
    (hm1 : ∀ N, ratO.le (mf N) ratR.one) (hκ1 : ∀ N, ratO.le ratR.one (κf N)) (hκm : ∀ N, ratR.mul (κf N) (mf N) = ratR.one)
    (hms : ratO.le ratR.zero ms) (hms0 : ms ≠ ratR.zero) (hmsN : ∀ N, ratO.le ms (mf N)) (hκs : ∀ N, ratO.le (κf N) κs)
    (hu0 : ratO.le ratR.zero u) (hu1 : ratO.le u ratR.one) (hx : ratO.le ratR.zero x) (hy : ratO.le ratR.zero y)
    (hsmall : ∀ N, ratO.le (ratR.mul (ratR.add (ratR.add (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))
        (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))) (ratR.mul (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))
        (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1)))) (LinkIntegral.pwR ratR (ratR.mul (κf N) (κf N)) (4 * 24 + 1))) (ratR.mul u x))
    (hxy : ratO.le (ratR.mul x (LinkIntegral.pwR ratR (ratR.add ratR.one y) (4 * 24))) y)
    (hfar : ∀ i, i < (PV H0).length → nthB (ball (fun r => touch r p) (PV H0) Rr) i = true →
      touch (nthL (PV H0) i) q = false)
    (ε : Q) (hε : ratO.le ratR.zero ε) (hε0 : ε ≠ ratR.zero) :
    let s := cnt ((PV H0).map (fun r => touch r (GKS.zadd p q)))
    let Bs := ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (LinkIntegral.pwR ratR (ratR.mul κs κs) s))
      (ratR.mul (LinkIntegral.pwR ratR (ratR.add ratR.one y) s) (LinkIntegral.pwR ratR u Rr))
    ∃ N0, ∀ j, TMZ.AbsLe ratR ratO
      (ratR.mul (ratR.add Bs ε) (ratR.mul (ZNG G h H0 β (mpC ratR.one) (N0 + j)) (ZNG G h H0 β (mpC ratR.one) (N0 + j))))
      (ratR.add (ratR.add (ratR.mul (ZNG G h H0 β (mpMul Up Uq) (N0 + j)) (ZNG G h H0 β (mpC ratR.one) (N0 + j)))
          (ratR.neg (ratR.mul (ZNG G h H0 β Up (N0 + j)) (ZNG G h H0 β Uq (N0 + j)))))
        (ratR.add (ratR.mul (ZNG G h H0 β (mpMul Up Uq) (N0 + j)) (ZNG G h H0 β (mpC ratR.one) (N0 + j)))
          (ratR.neg (ratR.mul (ZNG G h H0 β Up (N0 + j)) (ZNG G h H0 β Uq (N0 + j)))))) := by
  intro s Bs
  have h2 : ratO.le ratR.zero (ratR.add ratR.one ratR.one) := TMZ.nn_add ratR ratO _ _ one_nn one_nn
  have h4 : ratO.le ratR.zero (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) := TMZ.nn_add ratR ratO _ _ h2 h2
  have hm : ∀ N, ratO.le ratR.zero (mf N) := fun N => ratO.le_trans _ _ _ hms (hmsN N)
  have hκs0 : ratO.le ratR.zero κs := ratO.le_trans _ _ _ one_nn (ratO.le_trans _ _ _ (hκ1 0) (hκs 0))
  have hBs : ratO.le ratR.zero Bs := GapWilsonN.B_nn κs u y s Rr (ratO.le_trans _ _ _ (hκ1 0) (hκs 0)) hu0 hy
  -- A_N ≤ 2^n
  have hA2 : ∀ N, ratO.le (ExpProdE.prodR ratR ExpRat.cfQ N (fun _ => β) (plaqL H0).length) (LinkIntegral.pwR ratR (ratR.add ratR.one ratR.one) (plaqL H0).length) := by
    intro N
    rw [prodR_const ratR ExpRat.cfQ N β]
    have e := ProdBridgeE.sumA_aT ratR ExpRat.cfQ rfl β N
    have hE : ratO.le (ExpProdE.expR ratR ExpRat.cfQ N β) (ratR.add ratR.one ratR.one) := by
      rw [← e]
      refine RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ ?_ (hm N))
      have q := hmε N
      generalize PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1) = t at q ⊢
      lib_lc ratR [q] [ratR.one]
    have hE0 : ratO.le ratR.zero (ExpProdE.expR ratR ExpRat.cfQ N β) := by
      rw [← e]
      exact TMZ.nn_add ratR ratO _ _ one_nn (TruncGap.sumA_nn ratR ratO _ (aT_nn β hβ) (N + 1))
    exact pw_mono' ratR ratO one_nn _ _ hE0 hE _
  -- the constants, as opaque names
  obtain ⟨As, eAs⟩ : ∃ a : Q, a = LinkIntegral.pwR ratR (ratR.add ratR.one ratR.one) (plaqL H0).length := ⟨_, rfl⟩
  have hAs : ratO.le ratR.zero As := eAs ▸ pw_nnG ratR ratO one_nn _ h2 _
  obtain ⟨Cs, eCs⟩ : ∃ c : Q, c = ratR.add (ratR.mul Bs (ratR.add (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add As ratR.one)) ratR.one))
      (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add (ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) As) (ratR.add ratR.one ratR.one))) := ⟨_, rfl⟩
  have hCs : ratO.le ratR.zero Cs := eCs ▸
    TMZ.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ hBs (TMZ.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ h2 (TMZ.nn_add ratR ratO _ _ hAs one_nn)) one_nn))
      (ratO.mul_nonneg _ _ h2 (TMZ.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ h4 hAs) h2))
  have h2ne : (ratR.add ratR.one ratR.one) ≠ ratR.zero := LibIVTRoot.two_ne0 ratR ratPos ratOF ExpRat.one_ne
  have hinv2 : ratR.mul (ratR.add ratR.one ratR.one) (invQ (ratR.add ratR.one ratR.one)) = ratR.one := ratOF.mul_inv _ h2ne
  have hi2 : ratO.le ratR.zero (invQ (ratR.add ratR.one ratR.one)) := PlaqW.inv_nn _ h2 h2ne
  have hi2ne : invQ (ratR.add ratR.one ratR.one) ≠ ratR.zero := fun e => ExpRat.one_ne (by rw [← hinv2, e]; lib_ring)
  obtain ⟨pm, epm⟩ : ∃ a : Q, a = LinkIntegral.pwR ratR ms (plaqL H0).length := ⟨_, rfl⟩
  have hpm : ratO.le ratR.zero pm := epm ▸ pw_nnG ratR ratO one_nn _ hms _
  have hpm1 : ratO.le pm ratR.one := epm ▸ pw_le1 ratR ratO one_nn _ hms (ratO.le_trans _ _ _ (hmsN 0) (hm1 0)) _
  have hpmne : pm ≠ ratR.zero := epm ▸ pw_ne ratR ratO ExpRat.one_ne _ hms hms0 one_nn _
  obtain ⟨μ, eμ⟩ : ∃ a : Q, a = ratR.mul pm (invQ (ratR.add ratR.one ratR.one)) := ⟨_, rfl⟩
  have hμ0 : ratO.le ratR.zero μ := eμ ▸ ratO.mul_nonneg _ _ hpm hi2
  have hμne : μ ≠ ratR.zero := eμ ▸ mul_ne ratR ratO _ _ hpm hpmne hi2ne
  have hμpm : ratO.le μ pm := RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ (by
      rw [eμ]
      generalize invQ (ratR.add ratR.one ratR.one) = i at hinv2 ⊢
      lib_lc ratR [hinv2] [pm]) hμ0)
  have hμ1 : ratO.le μ ratR.one := ratO.le_trans _ _ _ hμpm hpm1
  have hεμ : ratO.le ratR.zero (ratR.mul ε μ) := ratO.mul_nonneg _ _ hε hμ0
  have hD0 : ratR.add (ratR.add Cs (ratR.mul ε μ)) ratR.one ≠ ratR.zero := fun e => by
    apply ExpRat.one_ne
    apply ratO.le_antisymm _ _ _ one_nn
    exact RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ (by lib_lc ratR [e] [ratR.one])
      (TMZ.nn_add ratR ratO _ _ hCs hεμ))
  obtain ⟨d, ed⟩ : ∃ a : Q, a = invQ (ratR.add (ratR.add Cs (ratR.mul ε μ)) ratR.one) := ⟨_, rfl⟩
  have hDd : ratR.mul (ratR.add (ratR.add Cs (ratR.mul ε μ)) ratR.one) d = ratR.one := ed ▸ ratOF.mul_inv _ hD0
  have hd : ratO.le ratR.zero d := ed ▸ PlaqW.inv_nn _ (TMZ.nn_add ratR ratO _ _ (TMZ.nn_add ratR ratO _ _ hCs hεμ) one_nn) hD0
  have hdne : d ≠ ratR.zero := fun e => ExpRat.one_ne (by rw [← hDd, e]; lib_ring)
  have cd := choose_delta ratR ratO Cs ε μ d hCs hε hμ0 hμ1 hd hDd
  obtain ⟨δ, eδ⟩ : ∃ a : Q, a = ratR.mul (ratR.mul ε (ratR.mul μ μ)) d := ⟨_, rfl⟩
  rw [← eδ] at cd
  have hδne : δ ≠ ratR.zero := eδ ▸ mul_ne ratR ratO _ _ (ratO.mul_nonneg _ _ hε (ratO.mul_nonneg _ _ hμ0 hμ0))
    (mul_ne ratR ratO _ _ hε hε0 (mul_ne ratR ratO _ _ hμ0 hμne hμne)) hdne
  -- the truncation order
  have hβ' : ratPos.nn β := RatORing.nn_of_eq (by unfold LibRing.sub; lib_ring) hβ
  have hδ' : ratPos.nn δ := RatORing.nn_of_eq (by unfold LibRing.sub; lib_ring) cd.1
  obtain ⟨N0, hT0⟩ := TruncErr.T_small β δ hβ' hδ' hδne P
  refine ⟨N0, fun j => ?_⟩
  have hT := hT0 j
  rw [← hP] at hT
  -- per-order constants
  have hκN : ratO.le ratR.zero (κf (N0 + j)) := ratO.le_trans _ _ _ one_nn (hκ1 _)
  have hBN := GapWilsonN.B_nn (κf (N0 + j)) u y s Rr (hκ1 _) hu0 hy
  have hBle : ratO.le (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (LinkIntegral.pwR ratR (ratR.mul (κf (N0 + j)) (κf (N0 + j))) s))
      (ratR.mul (LinkIntegral.pwR ratR (ratR.add ratR.one y) s) (LinkIntegral.pwR ratR u Rr))) Bs :=
    mul_mono ratR ratO _ _ _ _
      (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ h2 h2) (pw_nnG ratR ratO one_nn _ (ratO.mul_nonneg _ _ hκN hκN) s))
      (mul_mono ratR ratO _ _ _ _ (ratO.mul_nonneg _ _ h2 h2) (ratO.le_refl _)
        (pw_nnG ratR ratO one_nn _ (ratO.mul_nonneg _ _ hκN hκN) s)
        (pw_mono' ratR ratO one_nn _ _ (ratO.mul_nonneg _ _ hκN hκN) (mul_mono ratR ratO _ _ _ _ hκN (hκs _) hκN (hκs _)) s))
      (ratO.mul_nonneg _ _ (pw_nnG ratR ratO one_nn _ (TMZ.nn_add ratR ratO _ _ one_nn hy) s) (pw_nnG ratR ratO one_nn _ hu0 Rr))
      (ratO.le_refl _)
  have hAN := GapWilsonN.A_nn β hβ (N0 + j) (plaqL H0).length
  have hAle : ratO.le (ExpProdE.prodR ratR ExpRat.cfQ (N0 + j) (fun _ => β) (plaqL H0).length) As := eAs ▸ hA2 (N0 + j)
  have hCle : ratO.le (ratR.add (ratR.mul (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (LinkIntegral.pwR ratR (ratR.mul (κf (N0 + j)) (κf (N0 + j))) s))
        (ratR.mul (LinkIntegral.pwR ratR (ratR.add ratR.one y) s) (LinkIntegral.pwR ratR u Rr)))
        (ratR.add (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add (ExpProdE.prodR ratR ExpRat.cfQ (N0 + j) (fun _ => β) (plaqL H0).length) ratR.one)) ratR.one))
        (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add (ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ExpProdE.prodR ratR ExpRat.cfQ (N0 + j) (fun _ => β) (plaqL H0).length)) (ratR.add ratR.one ratR.one))))
      Cs := by
    rw [eCs]
    exact ratO.add_le_add _ _ _ _
      (mul_mono ratR ratO _ _ _ _ hBN hBle
        (TMZ.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ h2 (TMZ.nn_add ratR ratO _ _ hAN one_nn)) one_nn)
        (ratO.add_le_add _ _ _ _ (mul_mono ratR ratO _ _ _ _ h2 (ratO.le_refl _) (TMZ.nn_add ratR ratO _ _ hAN one_nn)
          (ratO.add_le_add _ _ _ _ hAle (ratO.le_refl _))) (ratO.le_refl _)))
      (mul_mono ratR ratO _ _ _ _ h2 (ratO.le_refl _) (TMZ.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ h4 hAN) h2)
        (ratO.add_le_add _ _ _ _ (mul_mono ratR ratO _ _ _ _ h4 (ratO.le_refl _) hAN hAle) (ratO.le_refl _)))
  have hC := ratO.le_trans _ _ _ (mul_mono ratR ratO _ _ _ _ cd.1 (ratO.le_refl δ)
    (TMZ.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ hBN (TMZ.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ h2 (TMZ.nn_add ratR ratO _ _ hAN one_nn)) one_nn))
      (ratO.mul_nonneg _ _ h2 (TMZ.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ h4 hAN) h2))) hCle) cd.2.2.2
  have hμm : ratO.le (ratR.add μ δ) (LinkIntegral.pwR ratR (mf (N0 + j)) (plaqL H0).length) := by
    have a := ratO.add_le_add _ _ _ _ (ratO.le_refl μ) cd.2.2.1
    have e2 : ratR.add μ μ = pm := by
      rw [eμ]
      generalize invQ (ratR.add ratR.one ratR.one) = i at hinv2 ⊢
      lib_lc ratR [hinv2] [pm]
    rw [e2, epm] at a
    exact ratO.le_trans _ _ _ a (pw_mono' ratR ratO one_nn _ _ hms (hmsN _) _)
  have g : TMZ.AbsLe ratR ratO (ratR.mul (ratR.add (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (LinkIntegral.pwR ratR (ratR.mul (κf (N0 + j)) (κf (N0 + j))) s))
      (ratR.mul (LinkIntegral.pwR ratR (ratR.add ratR.one y) s) (LinkIntegral.pwR ratR u Rr))) ε) (ratR.mul (ZNG G h H0 β (mpC ratR.one) (N0 + j)) (ZNG G h H0 β (mpC ratR.one) (N0 + j))))
      (ratR.add (ratR.add (ratR.mul (ZNG G h H0 β (mpMul Up Uq) (N0 + j)) (ZNG G h H0 β (mpC ratR.one) (N0 + j)))
          (ratR.neg (ratR.mul (ZNG G h H0 β Up (N0 + j)) (ZNG G h H0 β Uq (N0 + j)))))
        (ratR.add (ratR.mul (ZNG G h H0 β (mpMul Up Uq) (N0 + j)) (ZNG G h H0 β (mpC ratR.one) (N0 + j)))
          (ratR.neg (ratR.mul (ZNG G h H0 β Up (N0 + j)) (ZNG G h H0 β Uq (N0 + j)))))) := GapWilsonG.gap_wilsonNG G h hh hN H0 hL β hβ (N0 + j) p q hpL hqL hpq Up Uq bp bq hUp hUq (mf (N0 + j)) (κf (N0 + j)) u x y Rr
    (hmε _) (hm _) (hm1 _) (hκ1 _) (hκm _) hu0 hu1 hx hy (hsmall _) hxy hfar ε δ μ hε cd.2.1 hμ0 hT hμm hC
  refine TMZ.abs_mono ratR ratO _ (ratR.mul (ratR.add Bs ε) (ratR.mul (ZNG G h H0 β (mpC ratR.one) (N0 + j)) (ZNG G h H0 β (mpC ratR.one) (N0 + j)))) _ g ?_
  have q := ratO.mul_nonneg _ _ (TMZ.nn_sub_of_le ratR ratO _ _ hBle) (sq_nn ratR ratO (ZNG G h H0 β (mpC ratR.one) (N0 + j)))
  refine TMZ.nn_eq ratR ratO _ _ ?_ q
  generalize (ZNG G h H0 β (mpC ratR.one) (N0 + j)) = w at q ⊢
  generalize Bs = b at hBle q ⊢
  generalize (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (LinkIntegral.pwR ratR (ratR.mul (κf (N0 + j)) (κf (N0 + j))) s))
      (ratR.mul (LinkIntegral.pwR ratR (ratR.add ratR.one y) s) (LinkIntegral.pwR ratR u Rr))) = c at hBle q ⊢
  lib_ring

end

end GapWilsonLimG

#print axioms GapWilsonLimG.gap_wilson_limG
