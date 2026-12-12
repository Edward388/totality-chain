/-
  ym/GapWilsonN — T45C-g1 step 53: the normalised strong-coupling clustering bound for the Wilson integrals Z_N of
  stmt/clay/WilsonG at one truncation order N (every gauge group G with a Haar integral h, periodic box H0):
  if the identification error T_N = Π_p E_N(β) − E_N(nβ) is at most δ ≤ 1, μ + δ ≤ m^n and δ C ≤ ε μ²
  (C = B(2(A + 1) + 1) + 2(4A + 2), A = Π_p E_N(β)), then
      |2 (Z_N(U_pU_q) Z_N(1) − Z_N(U_p) Z_N(U_q))| ≤ (B + ε) Z_N(1)².
    cnt_allT      the full mask has n entries
    A_nn, T_nn    A ≥ 0, T ≥ 0
    B_nn          the clustering constant is ≥ 0
    gap_wilsonN   the bound above
-/
import ym.GapWilsonZ
import ym.Z1Low
import ym.RatioGapF

namespace GapWilsonN

open YMChain hiding Site sites up planes tsh
open Closure Factor Seeds Degree Reach Indep Poly HaarE HaarPolyE DupAlgHE LibRat Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing GapWilson GapWilsonZ TorusFar TorusDeg TorusSh TorusSites WilsonMatch

theorem le_rw_left (a a' b : Q) (e : a = a') (h : ratO.le a b) : ratO.le a' b := by
  rw [← e]; exact h

theorem cnt_allT : ∀ n, cnt (ProdBridgeE.allT n) = n
  | 0 => rfl
  | n + 1 => congrArg (fun t => t + 1) (cnt_allT n)

theorem A_nn (β : Q) (hβ : ratO.le ratR.zero β) (N n : Nat) :
    ratO.le ratR.zero (ExpProdE.prodR ratR ExpRat.cfQ N (fun _ => β) n) := by
  have t := posC_ev (fun _ => β) (fun _ => hβ) _ (prodE_pos N n)
  rw [ExpProdE.prodE_ev] at t
  exact t

theorem T_nn (β : Q) (hβ : ratO.le ratR.zero β) (N n : Nat) :
    ratO.le ratR.zero (ratR.add (ExpProdE.prodR ratR ExpRat.cfQ N (fun _ => β) n)
      (ratR.neg (ExpProdE.expR ratR ExpRat.cfQ N (ExpProdE.sumR ratR (fun _ => β) n)))) := by
  have t := posC_ev (fun _ => β) (fun _ => hβ) _ (ExpProdE.dE_pos ratR ratO ExpRat.cfQ one_nn ExpRat.cfQ_nn N n)
  have de := ExpProdE.dE_eq ratR ExpRat.cfQ rfl ExpRat.lawQ (fun _ => β) N n
  have eT : ratR.add (ExpProdE.prodR ratR ExpRat.cfQ N (fun _ => β) n)
      (ratR.neg (ExpProdE.expR ratR ExpRat.cfQ N (ExpProdE.sumR ratR (fun _ => β) n)))
      = ExpProdE.evR ratR (fun _ => β) (ExpProdE.dE ratR ExpRat.cfQ N n) := by
    rw [← de]
    generalize ExpProdE.evR ratR (fun _ => β) (ExpProdE.dE ratR ExpRat.cfQ N n) = a
    generalize ExpProdE.expR ratR ExpRat.cfQ N (ExpProdE.sumR ratR (fun _ => β) n) = b
    lib_ring
  rw [eT]; exact t

theorem B_nn (κ u y : Q) (s Rr : Nat) (hκ1 : ratO.le ratR.one κ) (hu0 : ratO.le ratR.zero u) (hy : ratO.le ratR.zero y) :
    ratO.le ratR.zero (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one))
      (LinkIntegral.pwR ratR (ratR.mul κ κ) s)) (ratR.mul (LinkIntegral.pwR ratR (ratR.add ratR.one y) s) (LinkIntegral.pwR ratR u Rr))) := by
  have h2 : ratO.le ratR.zero (ratR.add ratR.one ratR.one) := TMZ.nn_add ratR ratO _ _ one_nn one_nn
  have hκ0 : ratO.le ratR.zero κ := ratO.le_trans _ _ _ one_nn hκ1
  exact ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ h2 h2) (pw_nn' _ (ratO.mul_nonneg _ _ hκ0 hκ0) s))
    (ratO.mul_nonneg _ _ (pw_nn' _ (TMZ.nn_add ratR ratO _ _ one_nn hy) s) (pw_nn' _ hu0 Rr))

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

/-- **the normalised strong-coupling clustering bound at one truncation order** -/
theorem gap_wilsonN (hN : 0 < G.N) (H0 : Nat) (hL : 0 < nLinks H0) (β : Q) (hβ : ratO.le ratR.zero β) (N : Nat)
    (p0 q0 : Site × (Dir × Dir)) (hp0 : memL p0 (PL H0)) (hq0 : memL q0 (PL H0))
    (m κ u x y : Q) (Rr : Nat)
    (hmε : ratR.add m (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1)) = ratR.one)
    (hm : ratO.le ratR.zero m) (hm1 : ratO.le m ratR.one)
    (hκ1 : ratO.le ratR.one κ) (hκm : ratR.mul κ m = ratR.one)
    (hu0 : ratO.le ratR.zero u) (hu1 : ratO.le u ratR.one) (hx : ratO.le ratR.zero x) (hy : ratO.le ratR.zero y)
    (hsmall : ratO.le (ratR.mul (ratR.add (ratR.add (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))
        (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))) (ratR.mul (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))
        (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1)))) (LinkIntegral.pwR ratR (ratR.mul κ κ) (4 * 24 + 1))) (ratR.mul u x))
    (hxy : ratO.le (ratR.mul x (LinkIntegral.pwR ratR (ratR.add ratR.one y) (4 * 24))) y)
    (hfar : ¬ dT H0 (2 * Rr + 2) p0.1 q0.1)
    (ε δ μ : Q) (hε : ratO.le ratR.zero ε) (hδ1 : ratO.le δ ratR.one) (hμ : ratO.le ratR.zero μ)
    (hTδ : ratO.le (ratR.add (ExpProdE.prodR ratR ExpRat.cfQ N (fun _ => β) (plaqL H0).length)
        (ratR.neg (ExpProdE.expR ratR ExpRat.cfQ N (ExpProdE.sumR ratR (fun _ => β) (plaqL H0).length)))) δ)
    (hμm : ratO.le (ratR.add μ δ) (LinkIntegral.pwR ratR m (plaqL H0).length))
    (hC : ratO.le (ratR.mul δ (ratR.add (ratR.mul
        (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one))
          (LinkIntegral.pwR ratR (ratR.mul κ κ) (cnt ((PV H0).map (fun r => touch r (GKS.zadd (vecT (nLinks H0) (quadOf H0 p0))
            (vecT (nLinks H0) (quadOf H0 q0))))))))
          (ratR.mul (LinkIntegral.pwR ratR (ratR.add ratR.one y) (cnt ((PV H0).map (fun r => touch r (GKS.zadd (vecT (nLinks H0) (quadOf H0 p0))
            (vecT (nLinks H0) (quadOf H0 q0))))))) (LinkIntegral.pwR ratR u Rr)))
        (ratR.add (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add (ExpProdE.prodR ratR ExpRat.cfQ N (fun _ => β) (plaqL H0).length) ratR.one)) ratR.one))
        (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add (ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one))
          (ExpProdE.prodR ratR ExpRat.cfQ N (fun _ => β) (plaqL H0).length)) (ratR.add ratR.one ratR.one)))))
      (ratR.mul ε (ratR.mul μ μ))) :
    let HW := HaarGenE.haarGen G h hh (nLinks H0)
    let n := (plaqL H0).length
    let w : Nat → HW.A := wC ratR ratO HW
      (fun i => PowCertE.sumC ratR ratO HW (ProdBridgeE.aT ratR ExpRat.cfQ β) (wpF G H0 i) (N + 1)) ratR.one
    let Up := wq G.N (quadOf H0 p0)
    let Uq := wq G.N (quadOf H0 q0)
    let Z : MP → Q := fun F => ZxE ratR ratO HW w (ProdBridgeE.allT n) F
    let Dd := ratR.add (ratR.mul (Z (mpMul Up Uq)) (Z (mpC ratR.one))) (ratR.neg (ratR.mul (Z Up) (Z Uq)))
    let s := cnt ((PV H0).map (fun r => touch r (GKS.zadd (vecT (nLinks H0) (quadOf H0 p0)) (vecT (nLinks H0) (quadOf H0 q0)))))
    let B := ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (LinkIntegral.pwR ratR (ratR.mul κ κ) s))
      (ratR.mul (LinkIntegral.pwR ratR (ratR.add ratR.one y) s) (LinkIntegral.pwR ratR u Rr))
    let W : MP → Q := fun F => ZNG G h H0 β F N
    let Wd := ratR.add (ratR.mul (W (mpMul Up Uq)) (W (mpC ratR.one))) (ratR.neg (ratR.mul (W Up) (W Uq)))
    TMZ.AbsLe ratR ratO (ratR.mul (ratR.add B ε) (ratR.mul (W (mpC ratR.one)) (W (mpC ratR.one)))) (ratR.add Wd Wd) := by
  intro HW n w Up Uq Z Dd s B W Wd
  have g := gap_wilsonZ G h hh hN H0 hL β hβ N p0 q0 hp0 hq0 m κ u x y Rr hmε hm hm1 hκ1 hκm hu0 hu1 hx hy hsmall hxy hfar
  have b1 : BoundE.Bd ratR ratO HW ratR.one (mpC ratR.one) := bd_one G h hh (nLinks H0)
  have z1 := zx_bd G h hh H0 hN hL β hβ N _ b1
  have d1 := d_bd G h hh H0 hN hL β hβ N _ b1
  have hlow := Z1Low.z1_low ratR ratO HW one_nn (wpF G H0) (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1) m
    (fun i => (bd_wpF G h hh H0 hN i).1) (fun i => (bd_wpF G h hh H0 hN i).2) (aT_nn β hβ) hmε hm (ProdBridgeE.allT n)
  have hlow2 := le_rw_left _ _ _ (congrArg (LinkIntegral.pwR ratR m) (cnt_allT n)) hlow
  exact RatioGapF.final_core ratR ratO _ B ε δ μ _ _ _ _ _ (A_nn β hβ N n) (B_nn κ u y s Rr hκ1 hu0 hy) hε
    (T_nn β hβ N n) hTδ hδ1 hμ hμm hlow2 z1 d1 hC g

end

end GapWilsonN

#print axioms GapWilsonN.le_rw_left
#print axioms GapWilsonN.cnt_allT
#print axioms GapWilsonN.A_nn
#print axioms GapWilsonN.T_nn
#print axioms GapWilsonN.B_nn
#print axioms GapWilsonN.gap_wilsonN
