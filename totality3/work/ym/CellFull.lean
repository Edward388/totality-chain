/-
  ym/CellFull — T45, CL1-b3 (Band0, region of BandP, step 47m-15do): **the data of a cell for the box and the doubled box on the lattice**.
  The cell of the box is that of ym/SmallPt: all its configurations are within σ of 1, seen from one turned base.  The upper bound is ym/CellCurv, the lower bound for the doubled
  box is ym/CellDn with the same base without the turn, and the Gaussian sums of the two bases are compared by ym/GauUni.
    hv      m ≤ D x and d D = 1 give d m ≤ x
    jnn     a grid sum of values which are not negative is not negative
    cell    **the data of ym/CellRep**, with constants which do not depend on the cell: the one condition left on them is num
  The numbers are not chosen here; BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.CellDn
import ym.CellDat
import ym.CellCurv
import ym.GauUni

namespace CellFull

open YMChain QBinom UVRec TwistGap SheetSum
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open TreeAll
open AxOne hiding ex
open FreeLnk
open GridBox hiding mv
open CurlMove (m1)
open PlaqMove (Nb)
open SliceGp (Un Cf cfG)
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
open GridCfg (yc tv fw pts)
open BasePlain (bs)
open BmpMean (gf)
open PivRan (Kc)
open BoxAt (u1)

theorem hv (d D m x : Q) (d0 : ratO.le ratR.zero d) (hd : ratR.mul d D = ratR.one) (h : ratO.le m (ratR.mul D x)) : ratO.le (ratR.mul d m) x := by
  refine ratO.le_trans _ _ _ (ExpProdTail.mul_le_l ratR ratO _ d0 h) (R2aAbs.leq ratR ratO _ _ ?_)
  rw [← ratR.mul_assoc, hd, ratR.one_mul]

theorem jnn (G n : Nat) (f : Vn Nat n → Q) (h : ∀ z, ratO.le ratR.zero (f z)) : ratO.le ratR.zero (JJ (J1 G) n f) := by
  have a := PivGau.jj_sc (J1 G) (PivGrid.mo G) (PivGrid.sc G) ratR.zero n (fun _ => ratR.one)
  have b := PivGau.jj_mo (J1 G) (PivGrid.mo G) n (fun _ => ratR.mul ratR.zero ratR.one) f (fun z => ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (by lib_ring)) (h z))
  rw [a] at b
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) b
  generalize JJ (J1 G) n (fun _ => ratR.one) = x
  lib_ring

/-- a point of the grid acts on a configuration -/
def tr {i j : Nat} {T : Trs i j} (S : Sg T) (h e : Q) (z : Vn Nat (T.b + S.b)) (y : Cf ratR S.b) : Cf ratR S.b := (cfG ratR S.b).mu (tv S (fe (T.b + S.b) (xv h e (T.b + S.b) z))) y

section
variable {i j i' j' : Nat} {T : Trs i j} {T2 : Trs i' j'} (S : Sg T) (S2 : Sg T2)

set_option maxHeartbeats 4000000 in
/-- **the data of the cell** -/
theorem cell (l : List (Cf ratR S.b)) (l' : List (Cf ratR S2.b)) (p : Cf ratR S.b → Bool) (key : Cf ratR S.b → Nat) (ka : Nat) (a : Cf ratR S.b) (ha : a ∈ l) (pa : p a = true)
    -- the base
    (v0 v1 v2 v3 : Q × Q) (h0 : n2 ratR v0 = ratR.one) (h1 : n2 ratR v1 = ratR.one) (h2 : n2 ratR v2 = ratR.one) (h3 : n2 ratR v3 = ratR.one) (hu : n2 ratR u1 = ratR.one)
    (c0 : PowTree.C1 (pm ratR v0 v0)) (c1 : PowTree.C1 (pm ratR v1 v1)) (c2 : PowTree.C1 (pm ratR v2 v2)) (c3 : PowTree.C1 (pm ratR v3 v3)) (cu : PowTree.C1 (pm ratR u1 u1))
    (a1 b1 c k : Q) (hk : ratR.mul k (TwistGap.qn ratR (⟨ratR.zero, ⟨ratR.mul a1 c, ratR.mul b1 c, c⟩⟩ : H4 Q)) = ratR.one)
    (σ : Q) (H : ∀ y, p y = true → key a = key y → (∀ l, Nb ratR ratO (m1 ratR (yt v0 v1 v2 v3 k ⟨ratR.zero, ⟨ratR.mul a1 c, ratR.mul b1 c, c⟩⟩ (yc S y) l)) σ) ∧ ratO.le ratR.one (ratR.add (gf ka S.b a y) (gf ka S.b a y)))
    -- the grid
    (io : Q) (i0 : ratO.le ratR.zero io) (M : Nat) (h e : Q) (B ε : Q) (hB : ratO.le ratR.zero B) (hε : ratO.le ratR.zero ε) (N : Nat) (P : T4 B ε (N + 1)) (G : Nat) (ea : Q) (Ga : Nat)
    -- the two forms
    (μ μ' : Q) (μ0 : ratO.le ratR.zero μ) (μ0' : ratO.le ratR.zero μ') (E' : PD (T.b + S.b)) (hE' : Is (T.b + S.b) E' (FF S (pm ratR v0 v0) (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3) μ))
    (E2 : PD (T2.b + S2.b)) (hE2 : Is (T2.b + S2.b) E2 (FF S2 (pm ratR u1 u1) (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3) μ'))
    (Y m1' A : Q) (A0 : ratO.le ratR.zero A)
    (HG : ∀ E : PD (T.b + S.b), ok (T.b + S.b) E → pd (T.b + S.b) E = pd (T.b + S.b) E' → (∀ k, k < T.b + S.b → ratO.le μ (pvs (T.b + S.b) E k) ∧ ratO.le (pvs (T.b + S.b) E k) (ratR.add Kc μ)) →
      ∀ (a a2 : (n : Nat) → Vn Nat n → Q), (∀ k, k < T2.b + S2.b → ∀ r : Vn Nat k, Wi io M h e (pvs (T2.b + S2.b) E2) a2 k r = ratR.zero ∨
          (ratO.le (ratR.add (a2 k r) e) (ratR.neg Y) ∧ ratO.le Y (ratR.add (ratR.add (a2 k r) e) (ratR.mul (cN ratR G) h)))) →
        ratO.le (ratR.mul m1' (ratR.mul (JJ (J1 Ga) (T.b + S.b) (Wi io M h ea (pvs (T.b + S.b) E) a (T.b + S.b))) (JJ (J1 Ga) (T.b + S.b) (Wi io M h ea (pvs (T.b + S.b) E) a (T.b + S.b)))))
          (ratR.mul A (JJ (J1 G) (T2.b + S2.b) (Wi io M h e (pvs (T2.b + S2.b) E2) a2 (T2.b + S2.b)))))
    -- the upper bound
    (t : Q) (t0 : ratO.le ratR.zero t) (κ κ' : Q) (κ0 : ratO.le ratR.zero κ) (κ1 : ratO.le ratR.zero κ') (hκ : ratR.mul κ κ' = ratR.one) (Sa : Q) (Sa0 : ratO.le ratR.zero Sa)
    (K' S0 g w : Q) (w0 : ratO.le ratR.zero w) (hw : ratR.mul (cN ratR (M + 1)) w = ratR.one) (hSa : S0 = ratR.mul (lam io M) Sa)
    (er : Q) (her : er = ratR.mul (lam io M) (ratR.add (ratR.add (ratR.mul κ Sa) (ratR.mul (nP i j) (ratR.mul (ratR.add ratR.one κ') (ratR.mul (et t σ) (et t σ))))) (ratR.mul μ (ratR.mul (cN ratR (T.b + S.b)) (ratR.mul t t)))))
    (g2 : ratO.le (ratR.add (ratR.mul w (ratR.add S0 er)) (ratR.mul w (ratR.add S0 er))) ratR.one) (hg : ratO.le (ratR.mul w (ratR.mul (ratR.add S0 er) (ratR.add S0 er))) g) (g0 : ratO.le ratR.zero g)
    (hS : ratO.le S0 K') (hb : ratO.le (ratR.add (ratR.add K' er) (ratR.add g g)) B) (er0 : ratO.le ratR.zero er) (K0 : ratO.le ratR.zero K') (hK : ratO.le (ratR.mul (lam io M) (ratR.mul (nP i j) q4)) K')
    (X : Q) (hX : ∀ x, x < Ga → ratO.le (ratR.mul (ratR.add ea (ratR.mul (cN ratR x) h)) (ratR.add ea (ratR.mul (cN ratR x) h))) X) (ht : ratO.le (ratR.mul (cN ratR (T.b + S.b)) X) (ratR.mul t t))
    -- the lower bound
    (s : Q) (s0 : ratO.le ratR.zero s) (t' X' : Q) (t0' : ratO.le ratR.zero t') (X0' : ratO.le ratR.zero X') (hX' : ∀ a : Q, ratO.le (ratR.mul (ratR.mul io μ') a) (cN ratR (T2.b + S2.b)) → ratO.le a X')
    (ht' : ratO.le (ratR.add (ratR.add X' X') (ratR.add (ratR.mul s s) (ratR.mul s s))) (ratR.mul t' t'))
    (K2 K2' : Q) (K20 : ratO.le ratR.zero K2) (hK2 : ratO.le (ratR.mul (cN ratR (M + 1)) (cN ratR (T2.b + S2.b))) K2) (hKB : ratO.le K2 B) (hr : ratO.le (ratR.add K2 (ratR.mul (lam io M) (ratR.mul (nP i' j') (BoxNear.ee ratR t' s)))) K2')
    (hq : ratO.le (ratR.mul (lam io M) (ratR.mul (nP i' j') q4)) K2')
    (d : Q) (d0 : ratO.le ratR.zero d) (hd : ∀ v : Q, ratO.le (ratR.mul io (ratR.mul μ' v)) (cN ratR (T2.b + S2.b)) → ratO.le v (ratR.mul d d))
    (e1 : ratO.le e (ratR.neg (ratR.add Y (ratR.add s d)))) (e2 : ratO.le (ratR.add Y (ratR.add s d)) (ratR.add e (ratR.mul (cN ratR G) h)))
    (k1 k2 : Nat) (u : Q) (u0 : ratO.le ratR.zero u) (hk1 : ratO.le ratR.one (ratR.mul (cN ratR k1) u)) (hs : ratO.le (ratR.add (ratR.add u u) (ratR.add u u)) (ratR.mul s s))
    -- the constants
    (δ : Q) (δ0 : ratO.le ratR.zero δ) (hδ : ratR.mul δ (pwR ratR (ratR.add ratR.one ratR.one) k2) = ratR.one)
    (D : Q) (D0 : ratO.le ratR.zero D) (hD : ratR.mul D (ratR.mul A (ratR.mul (cp ε ((T2.b + S2.b) * (M + 1) + 1)) ratR.one)) = ratR.one) (m10 : ratO.le ratR.zero m1')
    (m0 lc V V' : Q)
    (num : ratO.le (ratR.mul m0 (ratR.mul (ratR.mul V (ratR.add (Qa ε (T.b + S.b) M N (ratR.add K' er) g) (Qa ε (T.b + S.b) M N (ratR.add K' er) g))) (ratR.mul V (ratR.add (Qa ε (T.b + S.b) M N (ratR.add K' er) g) (Qa ε (T.b + S.b) M N (ratR.add K' er) g)))))
      (ratR.mul lc (ratR.mul V' (ratR.mul D (ratR.mul (ex (N + 1) K2) m1'))))) :
    ∃ b, CellRep.Da l l' (tr S h ea) (tr S2 h e) (fw S (N + 1) (lam io M) K') (fw S2 (N + 1) (lam io M) K2') (pts Ga (T.b + S.b)) (pts G (T2.b + S2.b)) p key (gf ka S.b) (gf (k1 * k2) S2.b)
      (ratR.mul (ex (N + 1) (ratR.add K' (ratR.neg S0))) (JJ (J1 Ga) (T.b + S.b) (fun _ => ratR.one))) m0 lc V V' δ a b := by
  obtain ⟨E, hE, pE⟩ := CellUp.piv S a1 b1 c k hk v0 v1 v2 v3 μ E' hE'
  have rE := GauUni.ran_t S a1 b1 c k hk _ _ _ _ c0 c1 c2 c3 μ μ0 E hE
  have ee := ex_nn (N + 1) K2 K20
  refine CellDat.data l l' (tr S h ea) (tr S2 h e) _ _ _ _ p key (gf ka S.b) (gf (k1 * k2) S2.b) _ m0 lc V V' δ (bs u1 v1 v2 v3 hu h1 h2 h3 S2) a ha pa
    (fun x => ∃ a : (n : Nat) → Vn Nat n → Q, x = JJ (J1 Ga) (T.b + S.b) (Wi io M h ea (pvs (T.b + S.b) E) a (T.b + S.b))) (fun x hx => ?_)
    (Qa ε (T.b + S.b) M N (ratR.add K' er) g) (ratR.mul D (ratR.mul (ex (N + 1) K2) m1')) (ActUp.qa_nn (M := M) (N := N) (ε := ε) hε _ _ _ (nn_add ratR ratO _ _ K0 er0) g0) (ratO.mul_nonneg _ _ D0 (ratO.mul_nonneg _ _ ee m10)) δ0
    (fun y py ky => ⟨?_, (H y py ky).2⟩) (fun y => BmpMean.gf_1 (k1 * k2) S2.b _ y) (fun y => ?_) (fun x hx y _ => ?_) num
  · obtain ⟨a, hxa⟩ := hx
    rw [hxa]
    exact jnn Ga (T.b + S.b) _ (fun r => PivGrid.wi_nn io M h ea (pvs (T.b + S.b) E) a (T.b + S.b) r)
  · obtain ⟨σ', q⟩ := CellCurv.one S a1 b1 c k hk v0 v1 v2 v3 h0 h1 h2 h3 io i0 M h ea B ε hB hε N P μ μ0 E' hE' E hE (yc S y) (GridCfg.yc_u S y) σ (H y py ky).1 t t0 κ κ' κ0 κ1 hκ Sa Sa0 K' S0 g w w0 hw hSa er her g2 hg hS hb er0 hK Ga X hX ht
    refine ⟨_, ⟨as h ea σ' (T.b + S.b) E, rfl⟩, ?_⟩
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) q
    exact GridCfg.grid T S io M h ea (N + 1) Ga K' y
  · refine GaussSum.sm_nn ratR ratO _ _ (fun z _ => ?_)
    refine ex_nn (N + 1) _ (to_sub ratR ratO _ _ ?_)
    exact ratO.le_trans _ _ _ (ExpProdTail.mul_le_l ratR ratO _ (ratO.mul_nonneg _ _ (SU2CharExp.cN_nn ratR ratO CellGrid.o1 (M + 1)) i0) (CellGrid.ad_t _ (GridCfg.yc_u S2 _))) hq
  · obtain ⟨a, hxa⟩ := hx
    cases CellDn.dn S2 u1 v1 v2 v3 hu h1 h2 h3 cu c1 c2 c3 io i0 M h e B ε hB hε N P G μ' μ0' E2 hE2 s s0 t' X' t0' X0' hX' ht' K2 K2' K20 hK2 hKB hr hq d Y d0 hd e1 e2 (ratR.mul m1' (ratR.mul x x)) A A0
      (fun a2 cv => by
        rw [hxa]
        exact HG E hE.1 pE rE a a2 cv) k1 k2 u u0 hk1 hs y with
    | inl q =>
      refine Or.inl ?_
      have q' : ratO.le (ratR.mul (ratR.mul (ex (N + 1) K2) m1') (ratR.mul x x)) (ratR.mul (ratR.mul A (ratR.mul (cp ε ((T2.b + S2.b) * (M + 1) + 1)) ratR.one)) (GridAve.Sg (tr S2 h e) (fw S2 (N + 1) (lam io M) K2') (pts G (T2.b + S2.b)) y)) := by
        rw [ratR.mul_assoc, ratR.mul_assoc]
        exact q
      have z := hv D _ _ _ D0 hD q'
      rw [← ratR.mul_assoc] at z
      exact z
    | inr q =>
      refine Or.inr ?_
      have y1 := ExpProdTail.mul_le_l ratR ratO _ δ0 q
      rw [← ratR.mul_assoc, hδ, ratR.one_mul, ratR.mul_comm, ratR.one_mul] at y1
      exact y1
end

end CellFull
#print axioms CellFull.hv
#print axioms CellFull.jnn
#print axioms CellFull.cell
