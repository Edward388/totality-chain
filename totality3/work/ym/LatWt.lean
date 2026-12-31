/-
  ym/LatWt — T45, CL1-b3 (Band0, region of BandP, step 47m-15es): **the loss of the lattice, by weighted averages**.
  The theorem ym/CellLat.lat asks for numbers which cannot hold together.  Here the grid average is weighted with the function of a cell (ym/WtLoss), the cells are numbered at the configuration itself (ym/OwnKey),
  and the function of a cell has no lower bound in the hypotheses.  The two boxes have grids of one step h and of different lengths: the grid of the first box only covers a cell (tools/band_exact.py shows why).
    ad_0    the action is not negative
    lat     **(R ∫f)² κ₂ V' ≤ 4 K² (κ₁ V)² · 2 R' ∫f'**, with the numbers as hypotheses
  R and R' bound the grid sums of the function of a cell from below and from above; V and V' are its means.
  The numbers are not chosen here; BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.CellLat
import ym.CellWt
import ym.CellMove
import ym.OwnKey

namespace LatWt

open YMChain QBinom UVRec TwistGap SheetSum
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open TreeAll
open AxOne hiding ex
open FreeLnk
open GridBox hiding mv
open CurlMove (m1)
open PlaqMove (Nb)
open SliceGp (Un Cf unG cfG)
open SU2Char (cN)
open LinkIntegral (pwR)
open PivAdd (PD pd ok)
open PivFun (Is su fe)
open CellDbl (pvs)
open PivGau (Vn JJ)
open PivGrid (J1 Wi)
open ExpGain (ex ex_nn)
open TreeExp (T4 cp)
open ActLow (as lam)
open ActUp (Qa)
open ExpWei (xv)
open BoxLow (nP q4)
open BoxTurn (yt)
open CurvUp (et)
open TorCurl (n2 pm)
open GridCfg (yc tv fw pts de)
open BasePlain (bs)
open BmpMean (gf)
open PivRan (Kc)
open BoxAt (u1)
open BoxHol (Rg)
open BaseAny (c1 c2)
open TorBase (Bd)
open GaussSum (sm)
open CubeMono (I)
open PolyInv (Ri Li)
open LinkInv (Pd wn ln)
open SmallPt (pp kk)

theorem ad_0 {i j : Nat} (Y : Nat × Bx i j → H4 Q) (u : ∀ a, TwistGap.qn ratR (Y a) = ratR.one) : ratO.le ratR.zero (BoxTurn.Ad i j Y) :=
  GaussSum.sm_nn ratR ratO _ _ (fun q _ => by
    have a := BoxHol.df0 (CurlMove.plq ratR Y q)
    rw [BoxHol.df_w _ (BoxHol.plq_un Y u q)] at a
    exact a)

section
variable {i j i' j' : Nat} {T : Trs i j} {T2 : Trs i' j'} (S : Sg T) (S2 : Sg T2)

set_option maxHeartbeats 4000000 in
/-- **the loss of the lattice** -/
theorem lat (wq : Un ratR → Q) (lq : List (Un ratR)) (Dq : Nat) (wp : ∀ x, ratO.le ratR.zero (wq x)) (w1 : sm ratR wq lq = ratR.one) (hinv : ∀ f, Pd Dq f → Ri ratR (unG ratR) wq lq f ∧ Li ratR (unG ratR) wq lq f)
    -- the grid
    (io : Q) (i0 : ratO.le ratR.zero io) (M : Nat) (h e : Q) (B ε : Q) (hB : ratO.le ratR.zero B) (hε : ratO.le ratR.zero ε) (N : Nat) (P : T4 B ε (N + 1)) (G : Nat) (ea : Q) (Ga : Nat)
    -- the two forms
    (μ μ' : Q) (μ0 : ratO.le ratR.zero μ) (μ0' : ratO.le ratR.zero μ') (Y m1' A : Q) (A0 : ratO.le ratR.zero A)
    (HG : ∀ (w0 w1 w2 w3 : Q × Q), PowTree.C1 w0 → PowTree.C1 w1 → PowTree.C1 w2 → PowTree.C1 w3 →
      ∃ (E' : PD (T.b + S.b)) (E2 : PD (T2.b + S2.b)), Is (T.b + S.b) E' (FF S w0 w1 w2 w3 μ) ∧ Is (T2.b + S2.b) E2 (FF S2 u1 w1 w2 w3 μ') ∧
      ∀ E : PD (T.b + S.b), ok (T.b + S.b) E → pd (T.b + S.b) E = pd (T.b + S.b) E' → (∀ k, k < T.b + S.b → ratO.le μ (pvs (T.b + S.b) E k) ∧ ratO.le (pvs (T.b + S.b) E k) (ratR.add Kc μ)) →
      ∀ (a a2 : (n : Nat) → Vn Nat n → Q), (∀ k, k < T2.b + S2.b → ∀ r : Vn Nat k, Wi io M h e (pvs (T2.b + S2.b) E2) a2 k r = ratR.zero ∨
          (ratO.le (ratR.add (a2 k r) e) (ratR.neg Y) ∧ ratO.le Y (ratR.add (ratR.add (a2 k r) e) (ratR.mul (cN ratR G) h)))) →
        ratO.le (ratR.mul m1' (ratR.mul (JJ (J1 Ga) (T.b + S.b) (Wi io M h ea (pvs (T.b + S.b) E) a (T.b + S.b))) (JJ (J1 Ga) (T.b + S.b) (Wi io M h ea (pvs (T.b + S.b) E) a (T.b + S.b)))))
          (ratR.mul A (JJ (J1 G) (T2.b + S2.b) (Wi io M h e (pvs (T2.b + S2.b) E2) a2 (T2.b + S2.b)))))
    -- the function of the cell
    (k1 k2 : Nat) (u : Q) (u0 : ratO.le ratR.zero u)
    -- the upper bound
    (σ : Q) (σ0 : ratO.le ratR.zero σ)
    (t : Q) (t0 : ratO.le ratR.zero t) (κ κ' : Q) (κ0 : ratO.le ratR.zero κ) (κ1 : ratO.le ratR.zero κ') (hκ : ratR.mul κ κ' = ratR.one) (Sa : Q) (Sa0 : ratO.le ratR.zero Sa)
    (K' S0 g w : Q) (w0 : ratO.le ratR.zero w) (hw : ratR.mul (cN ratR (M + 1)) w = ratR.one) (hSa : S0 = ratR.mul (lam io M) Sa)
    (er : Q) (her : er = ratR.mul (lam io M) (ratR.add (ratR.add (ratR.mul κ Sa) (ratR.mul (nP i j) (ratR.mul (ratR.add ratR.one κ') (ratR.mul (et t σ) (et t σ))))) (ratR.mul μ (ratR.mul (cN ratR (T.b + S.b)) (ratR.mul t t)))))
    (g2 : ratO.le (ratR.add (ratR.mul w (ratR.add S0 er)) (ratR.mul w (ratR.add S0 er))) ratR.one) (hg : ratO.le (ratR.mul w (ratR.mul (ratR.add S0 er) (ratR.add S0 er))) g) (g0 : ratO.le ratR.zero g)
    (hS : ratO.le S0 K') (hb : ratO.le (ratR.add (ratR.add K' er) (ratR.add g g)) B) (er0 : ratO.le ratR.zero er) (K0 : ratO.le ratR.zero K') (hK : ratO.le (ratR.mul (lam io M) (ratR.mul (nP i j) q4)) K')
    (X : Q) (hX : ∀ x, x < Ga → ratO.le (ratR.mul (ratR.add ea (ratR.mul (cN ratR x) h)) (ratR.add ea (ratR.mul (cN ratR x) h))) X) (ht : ratO.le (ratR.mul (cN ratR (T.b + S.b)) X) (ratR.mul t t))
    -- the numbers of the configurations
    (nt ns kn : Nat) (qt : HalfOb.Pt i → Nat) (qs : HalfOb.Pt j → Nat) (hqt : Rg i nt qt) (hqs : Rg j ns qs) (L : Nat) (hN : nt + 1 ≤ L) (hM : ns + 1 ≤ L)
    (sa : Q) (sa0 : ratO.le ratR.zero sa) (hsa : ∀ A : Q, ratO.le (ratR.mul (lam io M) A) S0 → ratO.le A sa)
    (η : Q) (η0 : ratO.le ratR.zero η) (N0 : ratR.mul (cN ratR kn) (cN ratR kn) ≠ ratR.zero) (hη : ratO.le (cN ratR 4) (ratR.mul (ratR.mul (cN ratR kn) (cN ratR kn)) (ratR.mul η η)))
    (ρ rr : Q) (hh : Pos ratR ratO rr) (hgr : Pos ratR ratO (ratR.add ρ (ratR.neg (ratR.mul rr rr)))) (p1 : ratO.le (ratR.add ρ ρ) ratR.one)
    (hc : ratO.le (ratR.add (ratR.mul (c2 L) sa) (ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul rr rr))) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ρ (ratR.neg (ratR.mul rr rr))) ρ)))
    (hσ : ratO.le (ratR.add (ratR.add (ratR.add (ratR.add (ratR.add (ratR.add u u) (ratR.add u u)) (ratR.add (ratR.add u u) (ratR.add u u))) (ratR.add (ratR.mul (c1 T L) sa) (ratR.mul (c1 T L) sa))) (ratR.add (ratR.add (ratR.add (ratR.add u u) (ratR.add u u)) (ratR.add (ratR.add u u) (ratR.add u u))) (ratR.add (ratR.mul (c1 T L) sa) (ratR.mul (c1 T L) sa))))
      (ratR.add (ratR.add (ratR.add ratR.zero ratR.zero) (ratR.add (Bd ρ rr) (Bd ρ rr))) (ratR.add (ratR.add ratR.zero ratR.zero) (ratR.add (Bd ρ rr) (Bd ρ rr))))) (ratR.mul σ σ))
    -- the near range of the grid sum
    (C : Q) (hC : ratR.mul (c1 T L) sa = C) (v : Q) (v0 : ratO.le ratR.zero v) (v1 : ratO.le (ratR.mul v v) ratR.one)
    (hv : ratO.le (ratR.add (ratR.add C C) (ratR.add (ratR.add (ratR.add (ratR.mul η η) (ratR.mul η η)) (ratR.add C C)) (ratR.add (ratR.add (ratR.mul η η) (ratR.mul η η)) (ratR.add C C)))) (ratR.mul v v))
    -- the lower bound
    (s : Q) (s0 : ratO.le ratR.zero s) (t' X' : Q) (t0' : ratO.le ratR.zero t') (X0' : ratO.le ratR.zero X') (hX' : ∀ a : Q, ratO.le (ratR.mul (ratR.mul io μ') a) (cN ratR (T2.b + S2.b)) → ratO.le a X')
    (ht' : ratO.le (ratR.add (ratR.add X' X') (ratR.add (ratR.mul s s) (ratR.mul s s))) (ratR.mul t' t'))
    (K2 K2' : Q) (K20 : ratO.le ratR.zero K2) (hK2 : ratO.le (ratR.mul (cN ratR (M + 1)) (cN ratR (T2.b + S2.b))) K2) (hKB : ratO.le K2 B) (hr : ratO.le (ratR.add K2 (ratR.mul (lam io M) (ratR.mul (nP i' j') (BoxNear.ee ratR t' s)))) K2')
    (hq : ratO.le (ratR.mul (lam io M) (ratR.mul (nP i' j') q4)) K2')
    (d : Q) (d0 : ratO.le ratR.zero d) (hd : ∀ v : Q, ratO.le (ratR.mul io (ratR.mul μ' v)) (cN ratR (T2.b + S2.b)) → ratO.le v (ratR.mul d d))
    (e1 : ratO.le e (ratR.neg (ratR.add Y (ratR.add s d)))) (e2 : ratO.le (ratR.add Y (ratR.add s d)) (ratR.add e (ratR.mul (cN ratR G) h)))
    (hk1 : ratO.le ratR.one (ratR.mul (cN ratR k1) u)) (hs : ratO.le (ratR.add (ratR.add u u) (ratR.add u u)) (ratR.mul s s))
    (hkk : k1 * k2 + de 4 (N + 1 + 1) ≤ Dq)
    -- the constants
    (δ : Q) (δ0 : ratO.le ratR.zero δ) (hδ : ratR.mul δ (pwR ratR (ratR.add ratR.one ratR.one) k2) = ratR.one)
    (D : Q) (D0 : ratO.le ratR.zero D) (hD : ratR.mul D (ratR.mul A (ratR.mul (cp ε ((T2.b + S2.b) * (M + 1) + 1)) ratR.one)) = ratR.one) (m10 : ratO.le ratR.zero m1')
    (R R' : Q) (R0 : ratO.le ratR.zero R) (R0' : ratO.le ratR.zero R')
    (glo : ∀ b y : Cf ratR S.b, CellRat.Nb v S b y → ratO.le R (sm ratR (fun z => gf (k1 * k2) S.b b ((cfG ratR S.b).mu ((cfG ratR S.b).iv (tv S (fe (T.b + S.b) (xv h ea (T.b + S.b) z)))) y)) (pts Ga (T.b + S.b))))
    (ghi : ∀ b y : Cf ratR S2.b, ratO.le (sm ratR (fun z => gf (k1 * k2) S2.b b ((cfG ratR S2.b).mu ((cfG ratR S2.b).iv (tv S2 (fe (T2.b + S2.b) (xv h e (T2.b + S2.b) z)))) y)) (pts G (T2.b + S2.b))) R')
    (dl : ratO.le (ratR.add δ δ) (pwR ratR (LinkMass.ck wq lq (k1 * k2)) S2.b))
    (r er2 r' : Q) (Hr : r = ratR.mul (ex (N + 1) (ratR.add K' (ratR.neg S0))) (JJ (J1 Ga) (T.b + S.b) (fun _ => ratR.one)))
    (He : er2 = ratR.mul δ (ratR.mul (cN ratR (pts Ga (T.b + S.b)).length) (ex (N + 1) K'))) (Hr' : r' = ratR.mul R (ex (N + 1) (ratR.add K' (ratR.neg S0))))
    (zl : ratO.le (ratR.add (ratR.add (ratR.mul (cN ratR (GridKey.sz (GridKey.sz (kn + kn + 1) 4) 4)) (ratR.add (ratR.mul r (pwR ratR (LinkMass.ck wq lq (k1 * k2)) S.b)) er2)) r')
        (ratR.add (ratR.mul (cN ratR (GridKey.sz (GridKey.sz (kn + kn + 1) 4) 4)) (ratR.add (ratR.mul r (pwR ratR (LinkMass.ck wq lq (k1 * k2)) S.b)) er2)) r'))
      (ratR.mul R (I ratR (wn wq S.b) (ln lq S.b) (fw S (N + 1) (lam io M) K')))) :
    ratO.le (ratR.mul (ratR.mul (ratR.mul R (I ratR (wn wq S.b) (ln lq S.b) (fw S (N + 1) (lam io M) K'))) (ratR.mul R (I ratR (wn wq S.b) (ln lq S.b) (fw S (N + 1) (lam io M) K')))) (ratR.mul (ratR.mul D (ratR.mul (ex (N + 1) K2) m1')) (pwR ratR (LinkMass.ck wq lq (k1 * k2)) S2.b)))
      (ratR.mul (ratR.mul (ratR.mul (ratR.add (cN ratR (GridKey.sz (GridKey.sz (kn + kn + 1) 4) 4)) (cN ratR (GridKey.sz (GridKey.sz (kn + kn + 1) 4) 4))) (ratR.add (cN ratR (GridKey.sz (GridKey.sz (kn + kn + 1) 4) 4)) (cN ratR (GridKey.sz (GridKey.sz (kn + kn + 1) 4) 4))))
          (ratR.mul (ratR.mul (Qa ε (T.b + S.b) M N (ratR.add K' er) g) (pwR ratR (LinkMass.ck wq lq (k1 * k2)) S.b)) (ratR.mul (Qa ε (T.b + S.b) M N (ratR.add K' er) g) (pwR ratR (LinkMass.ck wq lq (k1 * k2)) S.b))))
        (ratR.add (ratR.mul R' (I ratR (wn wq S2.b) (ln lq S2.b) (fw S2 (N + 1) (lam io M) K2'))) (ratR.mul R' (I ratR (wn wq S2.b) (ln lq S2.b) (fw S2 (N + 1) (lam io M) K2'))))) := by
  subst Hr He Hr'
  have hDk : k1 * k2 ≤ Dq := Nat.le_trans (Nat.le_add_right _ _) hkk
  have x0 : ratO.le ratR.zero (ex (N + 1) (ratR.add K' (ratR.neg S0))) := ex_nn (N + 1) _ (to_sub ratR ratO _ _ hS)
  have j0 : ratO.le ratR.zero (JJ (J1 Ga) (T.b + S.b) (fun _ => ratR.one)) := CellFull.jnn Ga (T.b + S.b) _ (fun _ => RootLow.o1)
  have Fm0 := ratO.mul_nonneg _ _ (CellRep.cn (pts Ga (T.b + S.b)).length) (ex_nn (N + 1) K' K0)
  have top : ∀ y : Cf ratR S.b, ratO.le (fw S (N + 1) (lam io M) K' y) (ex (N + 1) K') := fun y => by
    have l0 : ratO.le ratR.zero (lam io M) := ratO.mul_nonneg _ _ (SU2CharExp.cN_nn ratR ratO CellGrid.o1 (M + 1)) i0
    have b := ratO.le_trans _ _ _ (ExpProdTail.mul_le_l ratR ratO _ l0 (CellGrid.ad_t _ (GridCfg.yc_u S y))) hK
    have a := ratO.mul_nonneg _ _ l0 (ad_0 (yc S y) (GridCfg.yc_u S y))
    unfold GridCfg.fw
    generalize ratR.mul (lam io M) (BoxTurn.Ad i j (yc S y)) = A at a b ⊢
    exact TrunStep.ex_mo (N + 1) _ _ (to_sub ratR ratO _ _ b) (of_cert ratR ratO _ _ _ a (by lib_ring))
  refine WtLoss.loss (P := Cf ratR S2.b) (wn wq S.b) (ln lq S.b) (LinkInv.wn_nn wq wp S.b) (TreeWt.cs1 (wn wq S.b) (ln lq S.b) (LinkInv.wn_one wq lq w1 S.b))
    (wn wq S2.b) (ln lq S2.b) (LinkInv.wn_nn wq wp S2.b) (TreeWt.cs1 (wn wq S2.b) (ln lq S2.b) (LinkInv.wn_one wq lq w1 S2.b)) (CellFull.tr S h ea) (CellFull.tr S2 h e)
    (fw S (N + 1) (lam io M) K') (fw S2 (N + 1) (lam io M) K2') (pts Ga (T.b + S.b)) (pts G (T2.b + S2.b)) (CellLat.fw0 S io i0 M N K' hK) (CellLat.fw0 S2 io i0 M N K2' hq)
    (OwnKey.pk S io M S0) (OwnKey.ko S nt ns kn) _ (OwnKey.ko_lt S nt ns kn)
    (gf (k1 * k2) S.b) (fun a z y => gf (k1 * k2) S.b a ((cfG ratR S.b).mu ((cfG ratR S.b).iv (tv S (fe (T.b + S.b) (xv h ea (T.b + S.b) z)))) y))
    (gf (k1 * k2) S2.b) (fun a z y => gf (k1 * k2) S2.b a ((cfG ratR S2.b).mu ((cfG ratR S2.b).iv (tv S2 (fe (T2.b + S2.b) (xv h e (T2.b + S2.b) z)))) y))
    (fun a z _ => CellMove.wt wq lq Dq hinv S (N + 1) (lam io M) K' (k1 * k2) hkk a _) (fun a z _ => CellMove.wt wq lq Dq hinv S2 (N + 1) (lam io M) K2' (k1 * k2) hkk a _)
    (fun a y => GaussSum.sm_nn ratR ratO _ _ (fun z _ => BmpMean.gf_nn (k1 * k2) S.b a _))
    (Qa ε (T.b + S.b) M N (ratR.add K' er) g) (ratR.mul D (ratR.mul (ex (N + 1) K2) m1')) _ _ δ (pwR ratR (LinkMass.ck wq lq (k1 * k2)) S.b) (pwR ratR (LinkMass.ck wq lq (k1 * k2)) S2.b) R R' _
    (ActUp.qa_nn (M := M) (N := N) (ε := ε) hε _ _ _ (nn_add ratR ratO _ _ K0 er0) g0) (ratO.mul_nonneg _ _ D0 (ratO.mul_nonneg _ _ (ex_nn (N + 1) K2 K20) m10)) (ratO.mul_nonneg _ _ x0 j0) (ratO.mul_nonneg _ _ δ0 Fm0) (ratO.mul_nonneg _ _ R0 x0) R0 R0' ?_ δ0
    (fun a => R2aAbs.leq ratR ratO _ _ (BmpMean.mean (w := wq) (l := lq) (D := Dq) hinv (k1 * k2) hDk S.b a)) (fun a => R2aAbs.leq ratR ratO _ _ (BmpMean.mean (w := wq) (l := lq) (D := Dq) hinv (k1 * k2) hDk S2.b a).symm) dl
    (fun a y ka0 ky E => glo a y (OwnKey.near S io M S0 nt ns kn qt qs hqt hqs L hN hM sa sa0 hsa η η0 N0 hη C hC v v0 hv v1 a y ka0 ky E)) ghi (fun y _ ky => ExpProdTail.mul_le_l ratR ratO _ R0 (OwnKey.far S io M S0 i0 K' hK N y ky)) zl (fun a _ ka => ?_)
  · rw [← BmpMean.mean (w := wq) (l := lq) (D := Dq) hinv (k1 * k2) hDk S.b (BasePlain.bs u1 u1 u1 u1 CellLat.n2_u CellLat.n2_u CellLat.n2_u CellLat.n2_u S)]
    exact GridAve.I_nn _ _ (LinkInv.wn_nn wq wp S.b) _ (fun y _ => BmpMean.gf_nn (k1 * k2) S.b _ y)
  · obtain ⟨v0', v1', v2', v3', a1, b1, c, k, h0, h1, h2, h3, hk, H⟩ := OwnKey.cell S io M S0 nt ns qt qs hqt hqs L hN hM sa sa0 hsa ρ rr hh hgr p1 hc _ σ σ0 hσ a ka
    have q0 := CellLat.c1_pm v0' h0
    have q1 := CellLat.c1_pm v1' h1
    have q2 := CellLat.c1_pm v2' h2
    have q3 := CellLat.c1_pm v3' h3
    have qu := CellLat.c1_pm u1 CellLat.n2_u
    obtain ⟨E', E2, i1, i2, hg'⟩ := HG _ _ _ _ q0 q1 q2 q3
    have i2' : Is (T2.b + S2.b) E2 (FF S2 (pm ratR u1 u1) (pm ratR v1' v1') (pm ratR v2' v2') (pm ratR v3' v3') μ') := by
      rw [BoxAt.pm_u]
      exact i2
    exact CellWt.cell S S2 (ln lq S.b) (ln lq S2.b) (k1 * k2) a v0' v1' v2' v3' h0 h1 h2 h3 CellLat.n2_u q0 q1 q2 q3 qu a1 b1 c k hk σ δ _ δ0 Fm0
      (fun y _ => by
        cases OwnKey.links S k1 k2 u u0 hk1 δ δ0 hδ a y with
        | inl n => exact Or.inl (H y n)
        | inr n => exact Or.inr n)
      io i0 M h e B ε hB hε N P G ea Ga μ μ' μ0 μ0' E' i1 E2 i2' Y m1' A A0 hg'
      t t0 κ κ' κ0 κ1 hκ Sa Sa0 K' S0 g w w0 hw hSa er her g2 hg g0 hS hb er0 K0 hK X hX ht
      s s0 t' X' t0' X0' hX' ht' K2 K2' K20 hK2 hKB hr hq d d0 hd e1 e2 k1 k2 u u0 hk1 hs δ δ0 hδ D D0 hD m10
      (fun y => WtLoss.sm_b (fun z => fw S (N + 1) (lam io M) K' (CellFull.tr S h ea z y)) _ (ex_nn (N + 1) K' K0) (pts Ga (T.b + S.b)) _ (Nat.le_refl _) (fun z _ => top _))
end

end LatWt
#print axioms LatWt.ad_0
#print axioms LatWt.lat
