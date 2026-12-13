/-
  ym/GapWilsonG — T45C-g5 step 9 (route (2)): strong-coupling clustering of the truncated Wilson weights of
  stmt/clay/WilsonG for two general observables (not only plaquettes), every gauge group G, at every truncation
  order N.  The observables Up, Uq are any polynomials with certified bounds |Up|, |Uq| ≤ K1 that depend only on the
  links of masks p, q (disjoint), with the ball of radius R around p (in the plaquette touch graph) missing q:
      −B Z₁² ≤ 2 (Z(Up Uq) Z₁ − Z(Up) Z(Uq)) ≤ B Z₁²,  B = (2K1)² (κ²)^s (1 + y)^s u^R,
  for the truncated-weight sums Z = ZxE (as in ym/GapWilson.gap_wilson, which is the plaquette case).
    gap_wilsonG   the statement above (TruncGap.gap_trunc with the plaquette weights of the box)
    gap_wilsonZG  the same for Z_N with the identification error (as GapWilsonZ.gap_wilsonZ), |U| ≤ 1
    gap_wilsonNG  the normalised bound |2(Z_N(UpUq)Z_N(1) − Z_N(Up)Z_N(Uq))| ≤ (B + ε) Z_N(1)² (as GapWilsonN.gap_wilsonN)
  Lean 4 core only, no axioms.
-/
import ym.GapWilsonN

namespace GapWilsonG

open YMChain hiding Site sites up planes tsh
open Closure Factor Seeds Degree Reach Indep Poly HaarE HaarPolyE DupAlgHE LibRat
  Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing TorusIdx TorusSh TorusSites TorusDeg TorusFar WilsonMatch
  GapWilson GapWilsonZ GapWilsonN

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **strong-coupling clustering for two general observables** -/
theorem gap_wilsonG (hN : 0 < G.N) (H0 : Nat) (β : Q) (hβ : ratO.le ratR.zero β) (N : Nat)
    (p q : List Nat) (hpL : p.length = nLinks H0) (hqL : q.length = nLinks H0) (hpq : disjN p q)
    (Up Uq : MP) (K1 : Q) (hK1 : ratO.le ratR.zero K1)
    (bp : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) K1 Up)
    (bq : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) K1 Uq)
    (hUp : depOn (p.map nzb) ((HaarGenE.haarGen G h hh (nLinks H0)).ev Up))
    (hUq : depOn (q.map nzb) ((HaarGenE.haarGen G h hh (nLinks H0)).ev Uq))
    (m κ u x y : Q) (Rr : Nat)
    (hmε : ratR.add m (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1)) = ratR.one)
    (hm : ratO.le ratR.zero m) (hm1 : ratO.le m ratR.one)
    (hκ1 : ratO.le ratR.one κ) (hκm : ratR.mul κ m = ratR.one)
    (hu0 : ratO.le ratR.zero u) (hu1 : ratO.le u ratR.one) (hx : ratO.le ratR.zero x) (hy : ratO.le ratR.zero y)
    (hsmall : ratO.le (ratR.mul (ratR.add (ratR.add (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))
        (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))) (ratR.mul (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))
        (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1)))) (LinkIntegral.pwR ratR (ratR.mul κ κ) (4 * 24 + 1))) (ratR.mul u x))
    (hxy : ratO.le (ratR.mul x (LinkIntegral.pwR ratR (ratR.add ratR.one y) (4 * 24))) y)
    (hfar : ∀ i, i < (PV H0).length → nthB (ball (fun r => touch r p) (PV H0) Rr) i = true →
      touch (nthL (PV H0) i) q = false) :
    let HW := HaarGenE.haarGen G h hh (nLinks H0)
    let n := (plaqL H0).length
    let w : Nat → HW.A := wC ratR ratO HW
      (fun i => PowCertE.sumC ratR ratO HW (ProdBridgeE.aT ratR ExpRat.cfQ β) (wpF G H0 i) (N + 1)) ratR.one
    let Z : MP → Q := fun F => ZxE ratR ratO HW w (ProdBridgeE.allT n) F
    let Dd := ratR.add (ratR.mul (Z (mpMul Up Uq)) (Z (mpC ratR.one))) (ratR.neg (ratR.mul (Z Up) (Z Uq)))
    let s := cnt ((PV H0).map (fun r => touch r (GKS.zadd p q)))
    let B := ratR.mul (ratR.mul (ratR.mul (ratR.add K1 K1) (ratR.add K1 K1)) (LinkIntegral.pwR ratR (ratR.mul κ κ) s))
      (ratR.mul (LinkIntegral.pwR ratR (ratR.add ratR.one y) s) (LinkIntegral.pwR ratR u Rr))
    ratO.le (ratR.neg (ratR.mul B (ratR.mul (Z (mpC ratR.one)) (Z (mpC ratR.one))))) (ratR.add Dd Dd) ∧
      ratO.le (ratR.add Dd Dd) (ratR.mul B (ratR.mul (Z (mpC ratR.one)) (Z (mpC ratR.one)))) := by
  intro HW n w Z Dd s B
  have hdegT := deg_T H0 (nLinks H0)
  rw [← PV_eq] at hdegT
  exact TruncGap.gap_trunc ratR ratO HW (DupGenM.dupGen G h hh (nLinks H0)) one_nn ExpRat.one_ne (PV H0)
    (fun i hi => by
      rw [PV_len] at hi
      show (nthL ((plaqL H0).map (vecT (nLinks H0))) i).length = _
      rw [nthL_mapQ _ _ i hi]; exact vecT_len _ _)
    p q hpL hqL hpq
    (wpF G H0) (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1) Up Uq m κ K1 u x y (4 * 24) Rr
    (fun i => dep_weights G h hh H0 _ (N + 1) i) hUp hUq
    (fun i => (bd_wpF G h hh H0 hN i).1) (fun i => (bd_wpF G h hh H0 hN i).2)
    (aT_nn β hβ) hmε hm hm1 hκ1 hκm hK1 bp.1 bp.2 bq.1 bq.2 hu0 hu1 hx hy hdegT hsmall hxy hfar
    (ProdBridgeE.allT n) ((ProdBridgeE.allT_len n).trans (PV_len H0).symm)

include hh in
/-- the clustering of two general observables for Z_N, with the identification error -/
theorem gap_wilsonZG (hN : 0 < G.N) (H0 : Nat) (hL : 0 < nLinks H0) (β : Q) (hβ : ratO.le ratR.zero β) (N : Nat)
    (p q : List Nat) (hpL : p.length = nLinks H0) (hqL : q.length = nLinks H0) (hpq : disjN p q)
    (Up Uq : MP) (bp : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) ratR.one Up)
    (bq : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) ratR.one Uq)
    (hUp : depOn (p.map nzb) ((HaarGenE.haarGen G h hh (nLinks H0)).ev Up))
    (hUq : depOn (q.map nzb) ((HaarGenE.haarGen G h hh (nLinks H0)).ev Uq))
    (m κ u x y : Q) (Rr : Nat)
    (hmε : ratR.add m (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1)) = ratR.one)
    (hm : ratO.le ratR.zero m) (hm1 : ratO.le m ratR.one)
    (hκ1 : ratO.le ratR.one κ) (hκm : ratR.mul κ m = ratR.one)
    (hu0 : ratO.le ratR.zero u) (hu1 : ratO.le u ratR.one) (hx : ratO.le ratR.zero x) (hy : ratO.le ratR.zero y)
    (hsmall : ratO.le (ratR.mul (ratR.add (ratR.add (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))
        (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))) (ratR.mul (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))
        (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1)))) (LinkIntegral.pwR ratR (ratR.mul κ κ) (4 * 24 + 1))) (ratR.mul u x))
    (hxy : ratO.le (ratR.mul x (LinkIntegral.pwR ratR (ratR.add ratR.one y) (4 * 24))) y)
    (hfar : ∀ i, i < (PV H0).length → nthB (ball (fun r => touch r p) (PV H0) Rr) i = true →
      touch (nthL (PV H0) i) q = false) :
    let HW := HaarGenE.haarGen G h hh (nLinks H0)
    let n := (plaqL H0).length
    let w : Nat → HW.A := wC ratR ratO HW
      (fun i => PowCertE.sumC ratR ratO HW (ProdBridgeE.aT ratR ExpRat.cfQ β) (wpF G H0 i) (N + 1)) ratR.one
    let Z : MP → Q := fun F => ZxE ratR ratO HW w (ProdBridgeE.allT n) F
    let Dd := ratR.add (ratR.mul (Z (mpMul Up Uq)) (Z (mpC ratR.one))) (ratR.neg (ratR.mul (Z Up) (Z Uq)))
    let s := cnt ((PV H0).map (fun r => touch r (GKS.zadd p q)))
    let B := ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (LinkIntegral.pwR ratR (ratR.mul κ κ) s))
      (ratR.mul (LinkIntegral.pwR ratR (ratR.add ratR.one y) s) (LinkIntegral.pwR ratR u Rr))
    let A := ExpProdE.prodR ratR ExpRat.cfQ N (fun _ => β) n
    let T := ratR.add A (ratR.neg (ExpProdE.expR ratR ExpRat.cfQ N (ExpProdE.sumR ratR (fun _ => β) n)))
    let W : MP → Q := fun F => ZNG G h H0 β F N
    let Wd := ratR.add (ratR.mul (W (mpMul Up Uq)) (W (mpC ratR.one))) (ratR.neg (ratR.mul (W Up) (W Uq)))
    let e := ratR.add (ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul A T))
      (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul T T))
    TMZ.AbsLe ratR ratO (ratR.add (ratR.mul B (ratR.mul (Z (mpC ratR.one)) (Z (mpC ratR.one)))) (ratR.add e e))
      (ratR.add Wd Wd) := by
  intro HW n w Z Dd s B A T W Wd e
  have g := gap_wilsonG G h hh hN H0 β hβ N p q hpL hqL hpq Up Uq ratR.one one_nn bp bq hUp hUq m κ u x y Rr hmε hm hm1 hκ1 hκm hu0 hu1 hx hy hsmall hxy hfar
  have hD : TMZ.AbsLe ratR ratO (ratR.mul B (ratR.mul (Z (mpC ratR.one)) (Z (mpC ratR.one)))) (ratR.add Dd Dd) :=
    abs_of_bd _ _ g
  have bpq : BoundE.Bd ratR ratO HW ratR.one (mpMul Up Uq) := bd_pq G h hh (nLinks H0) _ _ bp bq
  have b1 : BoundE.Bd ratR ratO HW ratR.one (mpC ratR.one) := bd_one G h hh (nLinks H0)
  have hA : ratO.le ratR.zero A := by
    have t := posC_ev (fun _ => β) (fun _ => hβ) _ (prodE_pos N n)
    rw [ExpProdE.prodE_ev] at t
    exact t
  have hT : ratO.le ratR.zero T := by
    have t := posC_ev (fun _ => β) (fun _ => hβ) _ (ExpProdE.dE_pos ratR ratO ExpRat.cfQ one_nn ExpRat.cfQ_nn N n)
    have de := ExpProdE.dE_eq ratR ExpRat.cfQ rfl ExpRat.lawQ (fun _ => β) N n
    have eT : T = ExpProdE.evR ratR (fun _ => β) (ExpProdE.dE ratR ExpRat.cfQ N n) := by
      show ratR.add (ExpProdE.prodR ratR ExpRat.cfQ N (fun _ => β) n) _ = _
      rw [← de]
      generalize ExpProdE.evR ratR (fun _ => β) (ExpProdE.dE ratR ExpRat.cfQ N n) = a
      generalize ExpProdE.expR ratR ExpRat.cfQ N (ExpProdE.sumR ratR (fun _ => β) n) = b
      lib_ring
    rw [eT]; exact t
  have z1 := zx_bd G h hh H0 hN hL β hβ N _ b1
  exact CombineGap.comb2 ratR ratO A T _ _ _ _ _ _ _ _ _ hA hT z1
    (zx_bd G h hh H0 hN hL β hβ N _ bp) (zx_bd G h hh H0 hN hL β hβ N _ bq) (zx_bd G h hh H0 hN hL β hβ N _ bpq)
    (d_bd G h hh H0 hN hL β hβ N _ b1) (d_bd G h hh H0 hN hL β hβ N _ bp) (d_bd G h hh H0 hN hL β hβ N _ bq)
    (d_bd G h hh H0 hN hL β hβ N _ bpq) hD

include hh in
/-- **the normalised clustering bound for two general observables at one truncation order** -/
theorem gap_wilsonNG (hN : 0 < G.N) (H0 : Nat) (hL : 0 < nLinks H0) (β : Q) (hβ : ratO.le ratR.zero β) (N : Nat)
    (p q : List Nat) (hpL : p.length = nLinks H0) (hqL : q.length = nLinks H0) (hpq : disjN p q)
    (Up Uq : MP) (bp : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) ratR.one Up)
    (bq : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) ratR.one Uq)
    (hUp : depOn (p.map nzb) ((HaarGenE.haarGen G h hh (nLinks H0)).ev Up))
    (hUq : depOn (q.map nzb) ((HaarGenE.haarGen G h hh (nLinks H0)).ev Uq))
    (m κ u x y : Q) (Rr : Nat)
    (hmε : ratR.add m (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1)) = ratR.one)
    (hm : ratO.le ratR.zero m) (hm1 : ratO.le m ratR.one)
    (hκ1 : ratO.le ratR.one κ) (hκm : ratR.mul κ m = ratR.one)
    (hu0 : ratO.le ratR.zero u) (hu1 : ratO.le u ratR.one) (hx : ratO.le ratR.zero x) (hy : ratO.le ratR.zero y)
    (hsmall : ratO.le (ratR.mul (ratR.add (ratR.add (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))
        (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))) (ratR.mul (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))
        (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1)))) (LinkIntegral.pwR ratR (ratR.mul κ κ) (4 * 24 + 1))) (ratR.mul u x))
    (hxy : ratO.le (ratR.mul x (LinkIntegral.pwR ratR (ratR.add ratR.one y) (4 * 24))) y)
    (hfar : ∀ i, i < (PV H0).length → nthB (ball (fun r => touch r p) (PV H0) Rr) i = true →
      touch (nthL (PV H0) i) q = false)
    (ε δ μ : Q) (hε : ratO.le ratR.zero ε) (hδ1 : ratO.le δ ratR.one) (hμ : ratO.le ratR.zero μ)
    (hTδ : ratO.le (ratR.add (ExpProdE.prodR ratR ExpRat.cfQ N (fun _ => β) (plaqL H0).length)
        (ratR.neg (ExpProdE.expR ratR ExpRat.cfQ N (ExpProdE.sumR ratR (fun _ => β) (plaqL H0).length)))) δ)
    (hμm : ratO.le (ratR.add μ δ) (LinkIntegral.pwR ratR m (plaqL H0).length))
    (hC : ratO.le (ratR.mul δ (ratR.add (ratR.mul
        (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one))
          (LinkIntegral.pwR ratR (ratR.mul κ κ) (cnt ((PV H0).map (fun r => touch r (GKS.zadd p
            q))))))
          (ratR.mul (LinkIntegral.pwR ratR (ratR.add ratR.one y) (cnt ((PV H0).map (fun r => touch r (GKS.zadd p
            q))))) (LinkIntegral.pwR ratR u Rr)))
        (ratR.add (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add (ExpProdE.prodR ratR ExpRat.cfQ N (fun _ => β) (plaqL H0).length) ratR.one)) ratR.one))
        (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add (ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one))
          (ExpProdE.prodR ratR ExpRat.cfQ N (fun _ => β) (plaqL H0).length)) (ratR.add ratR.one ratR.one)))))
      (ratR.mul ε (ratR.mul μ μ))) :
    let HW := HaarGenE.haarGen G h hh (nLinks H0)
    let n := (plaqL H0).length
    let w : Nat → HW.A := wC ratR ratO HW
      (fun i => PowCertE.sumC ratR ratO HW (ProdBridgeE.aT ratR ExpRat.cfQ β) (wpF G H0 i) (N + 1)) ratR.one
    let Z : MP → Q := fun F => ZxE ratR ratO HW w (ProdBridgeE.allT n) F
    let Dd := ratR.add (ratR.mul (Z (mpMul Up Uq)) (Z (mpC ratR.one))) (ratR.neg (ratR.mul (Z Up) (Z Uq)))
    let s := cnt ((PV H0).map (fun r => touch r (GKS.zadd p q)))
    let B := ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (LinkIntegral.pwR ratR (ratR.mul κ κ) s))
      (ratR.mul (LinkIntegral.pwR ratR (ratR.add ratR.one y) s) (LinkIntegral.pwR ratR u Rr))
    let W : MP → Q := fun F => ZNG G h H0 β F N
    let Wd := ratR.add (ratR.mul (W (mpMul Up Uq)) (W (mpC ratR.one))) (ratR.neg (ratR.mul (W Up) (W Uq)))
    TMZ.AbsLe ratR ratO (ratR.mul (ratR.add B ε) (ratR.mul (W (mpC ratR.one)) (W (mpC ratR.one)))) (ratR.add Wd Wd) := by
  intro HW n w Z Dd s B W Wd
  have g := gap_wilsonZG G h hh hN H0 hL β hβ N p q hpL hqL hpq Up Uq bp bq hUp hUq m κ u x y Rr hmε hm hm1 hκ1 hκm hu0 hu1 hx hy hsmall hxy hfar
  have b1 : BoundE.Bd ratR ratO HW ratR.one (mpC ratR.one) := bd_one G h hh (nLinks H0)
  have z1 := zx_bd G h hh H0 hN hL β hβ N _ b1
  have d1 := d_bd G h hh H0 hN hL β hβ N _ b1
  have hlow := Z1Low.z1_low ratR ratO HW one_nn (wpF G H0) (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1) m
    (fun i => (bd_wpF G h hh H0 hN i).1) (fun i => (bd_wpF G h hh H0 hN i).2) (aT_nn β hβ) hmε hm (ProdBridgeE.allT n)
  have hlow2 := le_rw_left _ _ _ (congrArg (LinkIntegral.pwR ratR m) (cnt_allT n)) hlow
  exact RatioGapF.final_core ratR ratO _ B ε δ μ _ _ _ _ _ (A_nn β hβ N n) (B_nn κ u y s Rr hκ1 hu0 hy) hε
    (T_nn β hβ N n) hTδ hδ1 hμ hμm hlow2 z1 d1 hC g

end

end GapWilsonG

#print axioms GapWilsonG.gap_wilsonG
#print axioms GapWilsonG.gap_wilsonZG
#print axioms GapWilsonG.gap_wilsonNG
