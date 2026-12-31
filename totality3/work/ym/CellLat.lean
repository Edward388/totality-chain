/-
  ym/CellLat — T45, CL1-b3 (Band0, region of BandP, step 47m-15dp): **the loss of the box on the lattice, from numbers only**.
  The cells of the configurations are those of ym/SmallPt, chosen among the configurations (ym/CellRep), and ym/CellFull gives their data.
    c1_pm   the square of a point of the unit circle
    fw0     the weight is not negative
    hits    configurations with the same number are seen by the function of the cell of each other
    lat     **m₀ (|X| Z₁)² ≤ 8 l n² |X'| Z₂** for the box and the doubled box with the gauge fixed on the tree
  The two boxes have grids of different lengths: that of the doubled box covers the support of the Gaussian weight, that of the box is short, so the term of mass costs little there.
  The conditions left are on numbers, the comparison of the Gaussian sums (HG, from ym/GauUni) and the lower bound of Z₁ (zl).  The numbers are not chosen here; BandP, Band0 and
  T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.CellFull
import ym.CellHit
import ym.SmallPt
import ym.TreeWt

namespace CellLat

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

theorem c1_pm (v : Q × Q) (h : n2 ratR v = ratR.one) : PowTree.C1 (pm ratR v v) := by
  have e : n2 ratR (pm ratR v v) = ratR.mul (n2 ratR v) (n2 ratR v) := by
    cases v with | mk a b =>
    dsimp only [n2, pm]
    lib_ring
  rw [h, ratR.one_mul] at e
  exact e

theorem n2_u : n2 ratR u1 = ratR.one := by
  dsimp only [n2, u1]
  lib_ring

section
variable {i j i' j' : Nat} {T : Trs i j} {T2 : Trs i' j'} (S : Sg T) (S2 : Sg T2)

theorem fw0 (io : Q) (i0 : ratO.le ratR.zero io) (M N : Nat) (K' : Q) (hK : ratO.le (ratR.mul (lam io M) (ratR.mul (nP i j) q4)) K') (y : Cf ratR S.b) : ratO.le ratR.zero (fw S (N + 1) (lam io M) K' y) := by
  refine ex_nn (N + 1) _ (to_sub ratR ratO _ _ ?_)
  exact ratO.le_trans _ _ _ (ExpProdTail.mul_le_l ratR ratO _ (ratO.mul_nonneg _ _ (SU2CharExp.cN_nn ratR ratO CellGrid.o1 (M + 1)) i0) (CellGrid.ad_t _ (GridCfg.yc_u S y))) hK

set_option maxHeartbeats 4000000 in
/-- **the loss of the lattice** -/
theorem lat (wq : Un ratR → Q) (lq : List (Un ratR)) (Dq : Nat) (wp : ∀ x, ratO.le ratR.zero (wq x)) (w1 : sm ratR wq lq = ratR.one) (hinv : ∀ f, Pd Dq f → Ri ratR (unG ratR) wq lq f ∧ Li ratR (unG ratR) wq lq f)
    -- the grid
    (io : Q) (i0 : ratO.le ratR.zero io) (M : Nat) (h e : Q) (B ε : Q) (hB : ratO.le ratR.zero B) (hε : ratO.le ratR.zero ε) (N : Nat) (P : T4 B ε (N + 1)) (G : Nat) (ea : Q) (Ga : Nat)
    (hDq : de 4 (N + 1 + 1) ≤ Dq)
    -- the two forms
    (μ μ' : Q) (μ0 : ratO.le ratR.zero μ) (μ0' : ratO.le ratR.zero μ') (Y m1' A : Q) (A0 : ratO.le ratR.zero A)
    (HG : ∀ (w0 w1 w2 w3 : Q × Q), PowTree.C1 w0 → PowTree.C1 w1 → PowTree.C1 w2 → PowTree.C1 w3 →
      ∃ (E' : PD (T.b + S.b)) (E2 : PD (T2.b + S2.b)), Is (T.b + S.b) E' (FF S w0 w1 w2 w3 μ) ∧ Is (T2.b + S2.b) E2 (FF S2 u1 w1 w2 w3 μ') ∧
      ∀ E : PD (T.b + S.b), ok (T.b + S.b) E → pd (T.b + S.b) E = pd (T.b + S.b) E' → (∀ k, k < T.b + S.b → ratO.le μ (pvs (T.b + S.b) E k) ∧ ratO.le (pvs (T.b + S.b) E k) (ratR.add Kc μ)) →
      ∀ (a a2 : (n : Nat) → Vn Nat n → Q), (∀ k, k < T2.b + S2.b → ∀ r : Vn Nat k, Wi io M h e (pvs (T2.b + S2.b) E2) a2 k r = ratR.zero ∨
          (ratO.le (ratR.add (a2 k r) e) (ratR.neg Y) ∧ ratO.le Y (ratR.add (ratR.add (a2 k r) e) (ratR.mul (cN ratR G) h)))) →
        ratO.le (ratR.mul m1' (ratR.mul (JJ (J1 Ga) (T.b + S.b) (Wi io M h ea (pvs (T.b + S.b) E) a (T.b + S.b))) (JJ (J1 Ga) (T.b + S.b) (Wi io M h ea (pvs (T.b + S.b) E) a (T.b + S.b)))))
          (ratR.mul A (JJ (J1 G) (T2.b + S2.b) (Wi io M h e (pvs (T2.b + S2.b) E2) a2 (T2.b + S2.b)))))
    -- the upper bound
    (σ : Q) (σ0 : ratO.le ratR.zero σ)
    (t : Q) (t0 : ratO.le ratR.zero t) (κ κ' : Q) (κ0 : ratO.le ratR.zero κ) (κ1 : ratO.le ratR.zero κ') (hκ : ratR.mul κ κ' = ratR.one) (Sa : Q) (Sa0 : ratO.le ratR.zero Sa)
    (K' S0 g w : Q) (w0 : ratO.le ratR.zero w) (hw : ratR.mul (cN ratR (M + 1)) w = ratR.one) (hSa : S0 = ratR.mul (lam io M) Sa)
    (er : Q) (her : er = ratR.mul (lam io M) (ratR.add (ratR.add (ratR.mul κ Sa) (ratR.mul (nP i j) (ratR.mul (ratR.add ratR.one κ') (ratR.mul (et t σ) (et t σ))))) (ratR.mul μ (ratR.mul (cN ratR (T.b + S.b)) (ratR.mul t t)))))
    (g2 : ratO.le (ratR.add (ratR.mul w (ratR.add S0 er)) (ratR.mul w (ratR.add S0 er))) ratR.one) (hg : ratO.le (ratR.mul w (ratR.mul (ratR.add S0 er) (ratR.add S0 er))) g) (g0 : ratO.le ratR.zero g)
    (hS : ratO.le S0 K') (hb : ratO.le (ratR.add (ratR.add K' er) (ratR.add g g)) B) (er0 : ratO.le ratR.zero er) (K0 : ratO.le ratR.zero K') (hK : ratO.le (ratR.mul (lam io M) (ratR.mul (nP i j) q4)) K')
    -- the numbers of the configurations
    (nt ns kn : Nat) (qt : HalfOb.Pt i → Nat) (qs : HalfOb.Pt j → Nat) (hqt : Rg i nt qt) (hqs : Rg j ns qs) (L : Nat) (hN : nt + 1 ≤ L) (hM : ns + 1 ≤ L)
    (sa : Q) (sa0 : ratO.le ratR.zero sa) (hsa : ∀ A : Q, ratO.le (ratR.mul (lam io M) A) S0 → ratO.le A sa)
    (tg : Q) (tg0 : ratO.le ratR.zero tg) (hX : ∀ x, x < Ga → ratO.le (ratR.mul (ratR.add ea (ratR.mul (cN ratR x) h)) (ratR.add ea (ratR.mul (cN ratR x) h))) (ratR.mul tg tg)) (ht : ratO.le (ratR.mul (cN ratR (T.b + S.b)) (ratR.mul tg tg)) (ratR.mul t t))
    (η : Q) (η0 : ratO.le ratR.zero η) (N0 : ratR.mul (cN ratR kn) (cN ratR kn) ≠ ratR.zero) (hη : ratO.le (cN ratR 4) (ratR.mul (ratR.mul (cN ratR kn) (cN ratR kn)) (ratR.mul η η)))
    (ρ rr : Q) (hh : Pos ratR ratO rr) (hgr : Pos ratR ratO (ratR.add ρ (ratR.neg (ratR.mul rr rr)))) (p1 : ratO.le (ratR.add ρ ρ) ratR.one)
    (hc : ratO.le (ratR.add (ratR.mul (c2 L) sa) (ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul rr rr))) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ρ (ratR.neg (ratR.mul rr rr))) ρ)))
    (e0 : Q) (he0 : ratR.mul (ratR.add tg tg) (ratR.add tg tg) = e0)
    (hσ : ratO.le (ratR.add (ratR.add (ratR.add (ratR.add e0 e0) (ratR.add (ratR.mul (c1 T L) sa) (ratR.mul (c1 T L) sa))) (ratR.add (ratR.add e0 e0) (ratR.add (ratR.mul (c1 T L) sa) (ratR.mul (c1 T L) sa))))
      (ratR.add (ratR.add (ratR.add (ratR.mul η η) (ratR.mul η η)) (ratR.add (Bd ρ rr) (Bd ρ rr))) (ratR.add (ratR.add (ratR.mul η η) (ratR.mul η η)) (ratR.add (Bd ρ rr) (Bd ρ rr))))) (ratR.mul σ σ))
    -- the function of the cell
    (ka : Nat) (hka : ka ≤ Dq) (ua : Q) (ua0 : ratO.le ratR.zero ua) (ua1 : ratO.le ua ratR.one) (b : Q) (hb' : ratR.add (ratR.add e0 e0) (ratR.add (ratR.mul (c1 T L) sa) (ratR.mul (c1 T L) sa)) = b)
    (hW : ratO.le (ratR.add (ratR.add b b) (ratR.add (ratR.add (ratR.add (ratR.mul η η) (ratR.mul η η)) (ratR.add b b)) (ratR.add (ratR.add (ratR.mul η η) (ratR.mul η η)) (ratR.add b b)))) (ratR.add (ratR.add ua ua) (ratR.add ua ua)))
    (hua : ratO.le (ratR.add (ratR.mul (cN ratR S.b) (ratR.mul (cN ratR ka) ua)) (ratR.mul (cN ratR S.b) (ratR.mul (cN ratR ka) ua))) ratR.one)
    -- the lower bound
    (s : Q) (s0 : ratO.le ratR.zero s) (t' X' : Q) (t0' : ratO.le ratR.zero t') (X0' : ratO.le ratR.zero X') (hX' : ∀ a : Q, ratO.le (ratR.mul (ratR.mul io μ') a) (cN ratR (T2.b + S2.b)) → ratO.le a X')
    (ht' : ratO.le (ratR.add (ratR.add X' X') (ratR.add (ratR.mul s s) (ratR.mul s s))) (ratR.mul t' t'))
    (K2 K2' : Q) (K20 : ratO.le ratR.zero K2) (hK2 : ratO.le (ratR.mul (cN ratR (M + 1)) (cN ratR (T2.b + S2.b))) K2) (hKB : ratO.le K2 B) (hr : ratO.le (ratR.add K2 (ratR.mul (lam io M) (ratR.mul (nP i' j') (BoxNear.ee ratR t' s)))) K2')
    (hq : ratO.le (ratR.mul (lam io M) (ratR.mul (nP i' j') q4)) K2')
    (d : Q) (d0 : ratO.le ratR.zero d) (hd : ∀ v : Q, ratO.le (ratR.mul io (ratR.mul μ' v)) (cN ratR (T2.b + S2.b)) → ratO.le v (ratR.mul d d))
    (e1 : ratO.le e (ratR.neg (ratR.add Y (ratR.add s d)))) (e2 : ratO.le (ratR.add Y (ratR.add s d)) (ratR.add e (ratR.mul (cN ratR G) h)))
    (k1 k2 : Nat) (u : Q) (u0 : ratO.le ratR.zero u) (hk1 : ratO.le ratR.one (ratR.mul (cN ratR k1) u)) (hs : ratO.le (ratR.add (ratR.add u u) (ratR.add u u)) (ratR.mul s s))
    (hkk : k1 * k2 ≤ Dq)
    -- the constants
    (δ : Q) (δ0 : ratO.le ratR.zero δ) (hδ : ratR.mul δ (pwR ratR (ratR.add ratR.one ratR.one) k2) = ratR.one)
    (D : Q) (D0 : ratO.le ratR.zero D) (hD : ratR.mul D (ratR.mul A (ratR.mul (cp ε ((T2.b + S2.b) * (M + 1) + 1)) ratR.one)) = ratR.one) (m10 : ratO.le ratR.zero m1')
    (m0 lc : Q) (hm0 : Pos ratR ratO m0) (l0 : ratO.le ratR.zero lc)
    (num : ratO.le (ratR.mul m0 (ratR.mul (ratR.mul (pwR ratR (LinkMass.ck wq lq ka) S.b) (ratR.add (Qa ε (T.b + S.b) M N (ratR.add K' er) g) (Qa ε (T.b + S.b) M N (ratR.add K' er) g))) (ratR.mul (pwR ratR (LinkMass.ck wq lq ka) S.b) (ratR.add (Qa ε (T.b + S.b) M N (ratR.add K' er) g) (Qa ε (T.b + S.b) M N (ratR.add K' er) g)))))
      (ratR.mul lc (ratR.mul (pwR ratR (LinkMass.ck wq lq (k1 * k2)) S2.b) (ratR.mul D (ratR.mul (ex (N + 1) K2) m1')))))
    (dl : ratO.le (ratR.add δ δ) (pwR ratR (LinkMass.ck wq lq (k1 * k2)) S2.b))
    (zl : ratO.le (ratR.add (ratR.mul (ex (N + 1) (ratR.add K' (ratR.neg S0))) (JJ (J1 Ga) (T.b + S.b) (fun _ => ratR.one))) (ratR.mul (ex (N + 1) (ratR.add K' (ratR.neg S0))) (JJ (J1 Ga) (T.b + S.b) (fun _ => ratR.one))))
      (ratR.mul (cN ratR (pts Ga (T.b + S.b)).length) (I ratR (wn wq S.b) (ln lq S.b) (fw S (N + 1) (lam io M) K')))) :
    ratO.le (ratR.mul m0 (ratR.mul (ratR.mul (cN ratR (pts Ga (T.b + S.b)).length) (I ratR (wn wq S.b) (ln lq S.b) (fw S (N + 1) (lam io M) K'))) (ratR.mul (cN ratR (pts Ga (T.b + S.b)).length) (I ratR (wn wq S.b) (ln lq S.b) (fw S (N + 1) (lam io M) K')))))
      (ratR.mul (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul lc (ratR.add ratR.one ratR.one))) (ratR.mul (cN ratR (GridKey.sz (GridKey.sz (kn + kn + 1) 4) 4)) (cN ratR (GridKey.sz (GridKey.sz (kn + kn + 1) 4) 4))))
        (ratR.mul (cN ratR (pts G (T2.b + S2.b)).length) (I ratR (wn wq S2.b) (ln lq S2.b) (fw S2 (N + 1) (lam io M) K2')))) := by
  have m1 : ∀ n, I ratR (wn wq n) (ln lq n) (fun _ => ratR.one) = ratR.one := fun n => TreeWt.cs1 (wn wq n) (ln lq n) (LinkInv.wn_one wq lq w1 n) ratR.one
  have hD1 : de 4 (N + 1 + 1) ≤ Dq := hDq
  refine CellRep.loss (P := Cf ratR S2.b) (wn wq S.b) (ln lq S.b) (LinkInv.wn_nn wq wp S.b) (wn wq S2.b) (ln lq S2.b) (LinkInv.wn_nn wq wp S2.b) (CellFull.tr S h ea) (CellFull.tr S2 h e)
    (fw S (N + 1) (lam io M) K') (fw S2 (N + 1) (lam io M) K2') (pts Ga (T.b + S.b)) (pts G (T2.b + S2.b)) (fun z _ => ?_) (fun z _ => ?_) (fw0 S io i0 M N K' hK) (fw0 S2 io i0 M N K2' hq)
    (pp S io M h ea Ga S0) (kk S io M h ea Ga S0 nt ns kn) _ (SmallPt.kk_lt S io M h ea Ga S0 nt ns kn) (gf ka S.b) (gf (k1 * k2) S2.b) (fun a y => BmpMean.gf_nn ka S.b a y)
    (ratR.mul (ex (N + 1) (ratR.add K' (ratR.neg S0))) (JJ (J1 Ga) (T.b + S.b) (fun _ => ratR.one))) m0 lc (pwR ratR (LinkMass.ck wq lq ka) S.b) (pwR ratR (LinkMass.ck wq lq (k1 * k2)) S2.b) δ hm0 l0
    (fun a => R2aAbs.leq ratR ratO _ _ ?_) (fun a => R2aAbs.leq ratR ratO _ _ ?_) ?_ ?_ (fun y _ py => ?_) (fun a ha pa => ?_)
  · exact GridCfg.inv (S := S) (w := wq) (l := lq) (D := Dq) (N := N + 1) (lm := lam io M) (K' := K') hinv hD1 _
  · exact GridCfg.inv (S := S2) (w := wq) (l := lq) (D := Dq) (N := N + 1) (lm := lam io M) (K' := K2') hinv hD1 _
  · exact BmpMean.mean (w := wq) (l := lq) (D := Dq) hinv ka hka S.b a
  · exact (BmpMean.mean (w := wq) (l := lq) (D := Dq) hinv (k1 * k2) hkk S2.b a).symm
  · rw [m1, ratR.mul_comm, ratR.one_mul]
    exact dl
  · rw [m1, ratR.mul_comm, ratR.one_mul]
    exact zl
  · exact SmallPt.far S io M h ea Ga S0 i0 K' hK N y py
  · obtain ⟨v0, v1, v2, v3, a1, b1, c, k, h0, h1, h2, h3, hk, H⟩ := SmallPt.cell S io M h ea Ga S0 nt ns kn qt qs hqt hqs L hN hM sa sa0 hsa tg tg0 hX η η0 N0 hη ρ rr hh hgr p1 hc e0 he0 σ σ0 hσ a pa
    have q0 := c1_pm v0 h0
    have q1 := c1_pm v1 h1
    have q2 := c1_pm v2 h2
    have q3 := c1_pm v3 h3
    have qu := c1_pm u1 n2_u
    obtain ⟨E', E2, i1, i2, hg'⟩ := HG _ _ _ _ q0 q1 q2 q3
    have i2' : Is (T2.b + S2.b) E2 (FF S2 (pm ratR u1 u1) (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3) μ') := by
      rw [BoxAt.pm_u]
      exact i2
    exact CellFull.cell S S2 (ln lq S.b) (ln lq S2.b) (pp S io M h ea Ga S0) (kk S io M h ea Ga S0 nt ns kn) ka a ha pa v0 v1 v2 v3 h0 h1 h2 h3 n2_u q0 q1 q2 q3 qu a1 b1 c k hk σ
      (fun y py ky => ⟨H y py ky, CellHit.hit S ka ua ua0 ua1 a y _ hW (fun d z hd => SmallPt.close S io M h ea Ga S0 nt ns kn qt qs hqt hqs L hN hM sa sa0 hsa tg tg0 hX η η0 N0 hη e0 he0 b hb' a y pa py ky d z hd) hua⟩)
      io i0 M h e B ε hB hε N P G ea Ga μ μ' μ0 μ0' E' i1 E2 i2' Y m1' A A0 hg'
      t t0 κ κ' κ0 κ1 hκ Sa Sa0 K' S0 g w w0 hw hSa er her g2 hg g0 hS hb er0 K0 hK (ratR.mul tg tg) hX ht
      s s0 t' X' t0' X0' hX' ht' K2 K2' K20 hK2 hKB hr hq d d0 hd e1 e2 k1 k2 u u0 hk1 hs δ δ0 hδ D D0 hD m10 m0 lc _ _ num
end

end CellLat
#print axioms CellLat.c1_pm
#print axioms CellLat.n2_u
#print axioms CellLat.fw0
#print axioms CellLat.lat
