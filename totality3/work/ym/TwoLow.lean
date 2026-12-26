/-
  ym/TwoLow — T45, CL1-b3, step 4a2 (iv): the partition function of the doubly twisted box from below, with a constant in the exponent
  that does not depend on the side.
    peak_gen  the peaked trial weight around any background of unit quaternions
    act_two   β S(W·U) ≥ βP − 100β − 10β Σ (1 − w_l(U)) for the background W of ym/TwoBg
    two_low   **e_N(βP (1 − l_j)) M_j^L ≤ e_N(100 β) Z_two(β) + T**, l_j = 120/(4j+122), on every box of side 2^k, k ≥ 1
  P plaquettes, L links, M_j = ∫ w^(2(j+29)), T the error of ym/RpLim, which tends to 0.  Lean 4 core only, no axioms.
-/
import ym.TwoBg

namespace TwoLow

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI IntPos UnitAct LeftInv BgPlaq OneLow
open SphPos hiding nP
open RadMom (ab)
open LinkGauge (plqS)
open TwistGap SheetSum RectStokes PlaqW TwistBox RpPlaq RpTwist BoxFlux RpLim LinkW WilPart TwoUp TwoBg
open LinkIntegral (pwR)
open SU2Char (cN)

section
variable (k : Nat)

/-! ## the peaked trial weight -/

/-- Q² (E(a) + N E'(a) (b − S − a)) -/
def Gl (b A a : Q) (j m : Nat) : MP :=
  (HB k).mul ((HB k).mul (Qw k j) (Qw k j)) ((HB k).add ((HB k).const (ratR.add (PolyJensen.E ratR a (2 * m + 2))
      (ratR.mul (ratR.mul (cN ratR (2 * m + 2)) (PolyJensen.E ratR a (2 * m + 1))) (ratR.add b (ratR.neg a)))))
    ((HB k).neg ((HB k).mul ((HB k).const (ratR.mul (cN ratR (2 * m + 2)) (PolyJensen.E ratR a (2 * m + 1))))
      (PeakProd.sumW ratR ratO (HB k) (wL 2) A (LS k)))))

theorem ev_Gl (b A a : Q) (j m : Nat) (c : List (Nat → Q)) : (HB k).ev (Gl k b A a j m) c =
    ratR.mul (ratR.mul ((HB k).ev (Qw k j) c) ((HB k).ev (Qw k j) c)) (ratR.add (PolyJensen.E ratR a (2 * m + 2))
      (ratR.mul (ratR.mul (cN ratR (2 * m + 2)) (PolyJensen.E ratR a (2 * m + 1)))
        (ratR.add (ratR.add b (ratR.neg ((HB k).ev (PeakProd.sumW ratR ratO (HB k) (wL 2) A (LS k)) c))) (ratR.neg a)))) := by
  unfold Gl
  generalize PeakProd.sumW ratR ratO (HB k) (wL 2) A (LS k) = S
  generalize Qw k j = q
  generalize PolyJensen.E ratR a (2 * m + 2) = e2
  generalize ratR.mul (cN ratR (2 * m + 2)) (PolyJensen.E ratR a (2 * m + 1)) = e1
  rw [(HB k).ev_mul ((HB k).mul q q), (HB k).ev_mul q q, (HB k).ev_add, (HB k).ev_const, (HB k).ev_neg, (HB k).ev_mul ((HB k).const e1) S, (HB k).ev_const]
  generalize (HB k).ev q c = x
  generalize (HB k).ev S c = s
  lib_ring

theorem int_Gl (b A : Q) (j m : Nat) (a : Q) (ha : a = ratR.add b (ratR.neg (ratR.mul (ratR.mul (cN ratR 4) (nP k)) (ratR.mul A (LinkWSU2.cc (2 * j)))))) :
    (HB k).I (Gl k b A a j m) = ratR.mul (PolyJensen.E ratR a (2 * m + 2)) (pwR ratR (haarSU2 (w0p 2 (2 * j))) (nL k)) := by
  have hM : ∀ i, i < nL k → (HB k).I ((HB k).mul (qL SU2 haarSU2 HaarOKSU2.haar_ok (nL k) j i) (qL SU2 haarSU2 HaarOKSU2.haar_ok (nL k) j i)) =
      haarSU2 (w0p 2 (2 * j)) := fun i hi => (int_q SU2 haarSU2 HaarOKSU2.haar_ok (nL k) j i hi).1
  have hc : ∀ i, i < nL k → (HB k).I ((HB k).mul ((HB k).mul (qL SU2 haarSU2 HaarOKSU2.haar_ok (nL k) j i) (qL SU2 haarSU2 HaarOKSU2.haar_ok (nL k) j i))
      (PeakProd.cm ratR ratO (HB k) (wL 2 i))) = ratR.mul (LinkWSU2.cc (2 * j)) (haarSU2 (w0p 2 (2 * j))) := fun i hi =>
    (int_q SU2 haarSU2 HaarOKSU2.haar_ok (nL k) j i hi).2.trans (LinkWSU2.w_gap (2 * j))
  have hq := at_qL SU2 haarSU2 HaarOKSU2.haar_ok (nL k) j
  have i1 : (HB k).I ((HB k).mul (Qw k j) (Qw k j)) = _ := PeakProd.peak_one ratR ratO (HB k) _ hq _ hM (nL k) (Nat.le_refl _)
  have i2 : (HB k).I ((HB k).mul ((HB k).mul (Qw k j) (Qw k j)) (PeakProd.sumW ratR ratO (HB k) (wL 2) A (LS k))) = _ :=
    PeakProd.I_sumW ratR ratO (HB k) (wL 2) A _ _ (LS k) (fun l hl =>
      PeakProd.peak_at ratR ratO (HB k) _ (wL 2) hq (at_wL SU2 haarSU2 HaarOKSU2.haar_ok (nL k)) _ _ hM hc (nL k) (Nat.le_refl _) l (ls_lt k l hl))
  rw [ls_len] at i2
  unfold Gl
  generalize PeakProd.sumW ratR ratO (HB k) (wL 2) A (LS k) = S at i2 ⊢
  generalize Qw k j = q at i1 i2 ⊢
  generalize PolyJensen.E ratR a (2 * m + 2) = e2
  generalize ratR.mul (cN ratR (2 * m + 2)) (PolyJensen.E ratR a (2 * m + 1)) = e1
  rw [(HB k).I_ext _ ((HB k).add ((HB k).mul ((HB k).const (ratR.add e2 (ratR.mul e1 (ratR.add b (ratR.neg a))))) ((HB k).mul q q))
      ((HB k).neg ((HB k).mul ((HB k).const e1) ((HB k).mul ((HB k).mul q q) S)))) (fun c => by
        rw [(HB k).ev_mul ((HB k).mul q q), (HB k).ev_add, (HB k).ev_add, (HB k).ev_neg, (HB k).ev_neg, (HB k).ev_mul ((HB k).const e1) S,
          (HB k).ev_mul _ ((HB k).mul q q), (HB k).ev_mul ((HB k).const e1) ((HB k).mul ((HB k).mul q q) S), (HB k).ev_mul ((HB k).mul q q) S, (HB k).ev_const, (HB k).ev_const]
        generalize (HB k).ev ((HB k).mul q q) c = x
        generalize (HB k).ev S c = y
        lib_ring), (HB k).I_add, HaarE.I_neg ratR ratO (HB k), (HB k).I_smul, (HB k).I_smul, i1, i2, ha]
  generalize pwR ratR (haarSU2 (w0p 2 (2 * j))) (nL k) = M
  generalize ratR.mul (cN ratR 4) (nP k) = u
  generalize LinkWSU2.cc (2 * j) = w
  lib_ring

/-- **the trial weight around a background** -/
theorem peak_gen (V : Nat → Nat → Q) (hV : ∀ b, n4 (V b) = ratR.one) (F : MP) (b A : Q) (j m : Nat) (a : Q)
    (ha : a = ratR.add b (ratR.neg (ratR.mul (ratR.mul (cN ratR 4) (nP k)) (ratR.mul A (LinkWSU2.cc (2 * j)))))) (a0 : ratO.le ratR.zero a)
    (h : ∀ rs : List (Nat → Q), rs.length = nL k → UL rs → ∃ y, ratO.le (ratR.add b (ratR.neg ((HB k).ev (PeakProd.sumW ratR ratO (HB k) (wL 2) A (LS k)) (cf rs)))) y ∧
      ratO.le (ratR.mul (qN (factN (2 * m + 2))) (ee (2 * m + 2) y)) (evC SU2.N F (cf (mv V 0 rs)))) :
    ratO.le (ratR.mul (PolyJensen.E ratR a (2 * m + 2)) (pwR ratR (haarSU2 (w0p 2 (2 * j))) (nL k))) (integN SU2 haarSU2 (nL k) F) := by
  rw [← int_Gl k b A j m a ha]
  refine int_le V hV (nL k) 0 F (Gl k b A a j m) (fun rs hl hu => ?_)
  obtain ⟨y, hy, hF⟩ := h rs hl hu
  refine ratO.le_trans _ _ _ ?_ hF
  have q := pq_u k j (cf rs) (by rw [len_cf, hl]) (uc_cf rs hu) (nL k) (Nat.le_refl _)
  change U01 ((HB k).ev (Qw k j) (cf rs)) at q
  have q2 := u_mul _ _ q q
  have t := tan_pt y a m
  have en : ratO.le ratR.zero (ratR.mul (qN (factN (2 * m + 2))) (ee (2 * m + 2) y)) := ratO.mul_nonneg _ _ (ActLim.fact_cN_pos _).1 (ev_nn _ m)
  rw [ExpGain.E_ex y (2 * m + 2)] at t
  change ratO.le _ (ratR.mul (qN (factN (2 * m + 2))) (ee (2 * m + 2) y)) at t
  have c1 := ratO.mul_nonneg _ _ (B2Box.cN_nn ratR ratO one_nn (2 * m + 2)) (PeakZ.E_nn ratR ratO one_nn _ a0 (2 * m + 1))
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (ev_Gl k b A a j m (cf rs))) ?_
  generalize ratR.mul ((HB k).ev (Qw k j) (cf rs)) ((HB k).ev (Qw k j) (cf rs)) = u at q2 ⊢
  generalize ratR.mul (qN (factN (2 * m + 2))) (ee (2 * m + 2) y) = v at t en ⊢
  generalize (HB k).ev (PeakProd.sumW ratR ratO (HB k) (wL 2) A (LS k)) (cf rs) = s at hy ⊢
  generalize PolyJensen.E ratR a (2 * m + 2) = e2 at t ⊢
  generalize PolyJensen.E ratR a (2 * m + 1) = e1 at t c1 ⊢
  generalize cN ratR (2 * m + 2) = n at t c1 ⊢
  have r1 := ratO.mul_nonneg _ _ q2.1 (UVRec.to_sub ratR ratO _ _ t)
  have r2 := ratO.mul_nonneg _ _ q2.1 (ratO.mul_nonneg _ _ c1 (UVRec.to_sub ratR ratO _ _ hy))
  have r3 := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ q2.2) en
  exact UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ (UVRec.nn_add ratR ratO _ _ r1 r2) r3) (by lib_ring)

/-! ## the action near a background -/

/-- a background as a function of the link number -/
def Vb (B : St → Nat → H4 Q) (b : Nat) : Nat → Q := co4 (B (LinkGauge.dc k b).1 (LinkGauge.dc k b).2)

theorem Vb_un (B : St → Nat → H4 Q) (hB : ∀ z μ, qn ratR (B z μ) = ratR.one) (b : Nat) : n4 (Vb k B b) = ratR.one := by
  rw [n4_hq]
  exact hB _ _

theorem lk_b (B : St → Nat → H4 Q) (rs : List (Nat → Q)) (hl : rs.length = nL k) (z : St) (μ : Nat) (hz : InB k z) (hμ : μ < 4) :
    lq (cf (mv (Vb k B) 0 rs)) (idx k z μ) = qm ratR (B z μ) (lq (cf rs) (idx k z μ)) := by
  rw [lq_mv (Vb k B) rs 0 _ (by rw [hl]; exact idx_lt k z μ hz hμ), Nat.zero_add]
  unfold Vb
  rw [LinkGauge.dc_idx k z μ hz hμ]
  rfl

/-- the four link terms of a plaquette -/
def X4 (c : List (Nat → Q)) (z : St) (p : Nat × Nat) : Q :=
  ratR.add (ratR.add (ratR.add (ratR.add ratR.one (ratR.neg (evC SU2.N (wL 2 (idx k z p.1)) c)))
    (ratR.add ratR.one (ratR.neg (evC SU2.N (wL 2 (idx k (up k z p.1) p.2)) c)))) (ratR.add ratR.one (ratR.neg (evC SU2.N (wL 2 (idx k (up k z p.2) p.1)) c))))
    (ratR.add ratR.one (ratR.neg (evC SU2.N (wL 2 (idx k z p.2)) c)))

theorem ev_X4 (A : Q) (c : List (Nat → Q)) : (HB k).ev (PeakProd.sumW ratR ratO (HB k) (wL 2) A (LS k)) c = ratR.mul A (SS k (X4 k c)) := by
  rw [ev_sumW]
  unfold LS
  rw [sl_lks, sl_plq]
  rfl

theorem one_pl (f1 f2 : Nat → Q × Q) (h1 : ∀ i, TorLink.nq (f1 i) = ratR.one) (h2 : ∀ i, TorLink.nq (f2 i) = ratR.one)
    (rs : List (Nat → Q)) (hl : rs.length = nL k) (hu : UL rs) (z : St) (p : Nat × Nat) (hz : InB k z) (hp : p ∈ pls) (δ : Q)
    (hδ : ratO.le (ratR.add ratR.one (ratR.neg (ratR.mul (sg FF z p) (pb f1 f2 k z p).w))) δ) :
    ratO.le (ratR.add ratR.one (ratR.neg (ratR.mul (sg FF z p) (Wv SU2.N k (valOf 8 (cf (mv (Vb k (wb f1 f2 k)) 0 rs))) z p))))
      (ratR.add (ratR.mul (cN ratR 10) (X4 k (cf rs) z p)) (ratR.mul (cN ratR 5) δ)) := by
  have h4 := pls_lt p hp
  have hc : (cf rs).length = nL k := by rw [len_cf, hl]
  have uc := uc_cf rs hu
  have L : (cf (mv (Vb k (wb f1 f2 k)) 0 rs)).length = nL k := by rw [len_cf, len_mv, hl]
  have wu := wb_un f1 f2 h1 h2 k
  have e : Wv SU2.N k (valOf 8 (cf (mv (Vb k (wb f1 f2 k)) 0 rs))) z p = _ := wv_lq (cf (mv (Vb k (wb f1 f2 k)) 0 rs)) (uc_cf _ (ul_mv (Vb k (wb f1 f2 k)) (Vb_un k _ wu) rs 0 hu))
    (idx k z p.1) (idx k (up k z p.1) p.2) (idx k (up k z p.2) p.1) (idx k z p.2)
    (by rw [L]; exact idx_lt k _ _ hz h4.1) (by rw [L]; exact idx_lt k _ _ (up_in k z hz _) h4.2)
    (by rw [L]; exact idx_lt k _ _ (up_in k z hz _) h4.1) (by rw [L]; exact idx_lt k _ _ hz h4.2)
  rw [e, lk_b k _ rs hl z p.1 hz h4.1, lk_b k _ rs hl _ p.2 (up_in k z hz _) h4.2, lk_b k _ rs hl _ p.1 (up_in k z hz _) h4.1, lk_b k _ rs hl z p.2 hz h4.2]
  have un := fun b => lq_un (cf rs) b uc
  have a := plaq5_low _ _ _ _ _ _ _ _ (sg FF z p) (BoxFlux.sgn_sq _) (wu z p.1) (wu (up k z p.1) p.2) (wu (up k z p.2) p.1) (wu z p.2)
    (un (idx k z p.1)) (un (idx k (up k z p.1) p.2)) (un (idx k (up k z p.2) p.1)) (un (idx k z p.2))
  refine ratO.le_trans _ _ _ a ?_
  have c5 := ratO.mul_nonneg _ _ (B2Box.cN_nn ratR ratO one_nn 5) (UVRec.to_sub ratR ratO _ _ hδ)
  change ratO.le ratR.zero (ratR.mul (cN ratR 5) (ratR.add δ (ratR.neg (ratR.add ratR.one (ratR.neg (ratR.mul (sg FF z p) (p4 (wb f1 f2 k z p.1) (wb f1 f2 k (up k z p.1) p.2) (wb f1 f2 k (up k z p.2) p.1) (wb f1 f2 k z p.2)).w)))))) at c5
  rw [w_two (cf rs) _ (by rw [hc]; exact idx_lt k _ _ hz h4.1) uc, w_two (cf rs) _ (by rw [hc]; exact idx_lt k _ _ (up_in k z hz _) h4.2) uc,
    w_two (cf rs) _ (by rw [hc]; exact idx_lt k _ _ (up_in k z hz _) h4.1) uc, w_two (cf rs) _ (by rw [hc]; exact idx_lt k _ _ hz h4.2) uc]
  refine UVRec.of_cert ratR ratO _ _ _ c5 ?_
  rw [show cN ratR 10 = ratR.mul (cN ratR 5) (cN ratR 2) from SU2CharExp.cN_mul ratR 5 2, show cN ratR 2 = ratR.add ratR.one (ratR.add ratR.one ratR.zero) from rfl]
  unfold X4
  generalize ratR.mul (sg FF z p) (p4 (wb f1 f2 k z p.1) (wb f1 f2 k (up k z p.1) p.2) (wb f1 f2 k (up k z p.2) p.1) (wb f1 f2 k z p.2)).w = g
  generalize evC SU2.N (wL 2 (idx k z p.1)) (cf rs) = x1
  generalize evC SU2.N (wL 2 (idx k (up k z p.1) p.2)) (cf rs) = x2
  generalize evC SU2.N (wL 2 (idx k (up k z p.2) p.1)) (cf rs) = x3
  generalize evC SU2.N (wL 2 (idx k z p.2)) (cf rs) = x4
  generalize cN ratR 5 = c
  lib_ring

theorem SS_mul (c : Q) (f : St → Nat × Nat → Q) : SS k (fun z p => ratR.mul c (f z p)) = ratR.mul c (SS k f) := by
  unfold SS
  exact (sl_ext _ _ _ (fun _ _ => sl_mul _ _ _)).trans (sl_mul _ _ _)

/-- **the action near the background** -/
theorem act_two (f1 f2 : Nat → Q × Q) (h1 : ∀ i, TorLink.nq (f1 i) = ratR.one) (h2 : ∀ i, TorLink.nq (f2 i) = ratR.one)
    (hd : ∀ z p, InB k z → p ∈ pls → ratO.le (ratR.add ratR.one (ratR.neg (ratR.mul (sg FF z p) (pb f1 f2 k z p).w))) (dp (TwoBg.tt (ratR.add (vk k) (vk k))) (TwoBg.tt (vk k)) p))
    (β : Q) (hβ : ratO.le ratR.zero β) (rs : List (Nat → Q)) (hl : rs.length = nL k) (hu : UL rs) :
    ratO.le (ratR.add (ratR.mul β (nP k)) (ratR.neg ((HB k).ev (PeakProd.sumW ratR ratO (HB k) (wL 2) (ratR.mul (cN ratR 10) β) (LS k)) (cf rs))))
      (ratR.add (ratR.mul β (cN ratR 100)) (ratR.mul β (Sg k (cf (mv (Vb k (wb f1 f2 k)) 0 rs))))) := by
  have p := RatLow.SS_le k _ _ (fun z p hz hp => one_pl k f1 f2 h1 h2 rs hl hu z p hz hp _ (hd z p hz hp))
  rw [SS_add k (fun _ _ => ratR.one) (fun z p => ratR.neg (ratR.mul (sg FF z p) (Wv SU2.N k (valOf 8 (cf (mv (Vb k (wb f1 f2 k)) 0 rs))) z p))), ss_neg,
    SS_add k (fun z p => ratR.mul (cN ratR 10) (X4 k (cf rs) z p)) (fun _ p => ratR.mul (cN ratR 5) (dp (TwoBg.tt (ratR.add (vk k) (vk k))) (TwoBg.tt (vk k)) p)),
    SS_mul, SS_mul k (cN ratR 5) (fun _ p => dp (TwoBg.tt (ratR.add (vk k) (vk k))) (TwoBg.tt (vk k)) p), def_sum, ← SU2CharExp.cN_mul] at p
  change ratO.le (ratR.add (nP k) (ratR.neg (Sg k (cf (mv (Vb k (wb f1 f2 k)) 0 rs))))) (ratR.add (ratR.mul (cN ratR 10) (SS k (X4 k (cf rs)))) (cN ratR 100)) at p
  rw [ev_X4]
  refine UVRec.of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ hβ (UVRec.to_sub ratR ratO _ _ p)) ?_
  generalize Sg k (cf (mv (Vb k (wb f1 f2 k)) 0 rs)) = x
  generalize nP k = P
  generalize SS k (X4 k (cf rs)) = y
  generalize cN ratR 10 = c
  generalize cN ratR 100 = d
  lib_ring

/-! ## the lower bound -/

/-- 120/(4j+122) -/
def l5 (j : Nat) : Q := ratR.mul (cN ratR 40) (LinkWSU2.cc (2 * (j + 29)))

theorem l5_mul (j : Nat) : ratR.mul (qN (4 * j + 122)) (l5 j) = qN 120 := by
  have a := LinkWSU2.cc_mul (2 * (j + 29))
  rw [show 2 * (2 * (j + 29)) + 6 = 4 * j + 122 by lib_nat] at a
  unfold l5
  generalize LinkWSU2.cc (2 * (j + 29)) = c at a ⊢
  generalize qN (4 * j + 122) = z at a ⊢
  refine Eq.trans (b := ratR.mul (cN ratR 40) (ratR.mul z c)) (by lib_ring) ?_
  rw [a, ← HaarPos.cN_q, ← HaarPos.cN_q, ← SU2CharExp.cN_mul]

theorem l5_le (j : Nat) : ratO.le ratR.zero (ratR.add ratR.one (ratR.neg (l5 j))) := by
  have a := l5_mul j
  apply B2Box.nn_cancel ratR ratO (qN (4 * j + 122)) _ (by
    rw [← HaarPos.cN_q]
    exact ActLog.cN_pos _ (Nat.succ_le_succ (Nat.zero_le _)))
  refine ratO.le_trans _ _ _ (B2Box.cN_nn ratR ratO one_nn (4 * j + 2)) (R2aAbs.leq ratR ratO _ _ ?_)
  refine Eq.trans (b := ratR.add (qN (4 * j + 122)) (ratR.neg (ratR.mul (qN (4 * j + 122)) (l5 j)))) ?_ ?_
  · rw [a, ← HaarPos.cN_q, ← HaarPos.cN_q, show 4 * j + 122 = (4 * j + 2) + 120 from rfl, SU2Char.cN_add ratR (4 * j + 2) 120]
    generalize cN ratR 120 = z
    generalize cN ratR (4 * j + 2) = y
    lib_ring
  · generalize qN (4 * j + 122) = z
    generalize l5 j = l
    lib_ring

/-- the exponent βP (1 − l_j) -/
def aT (β : Q) (j : Nat) : Q := ratR.mul (ratR.mul β (nP k)) (ratR.add ratR.one (ratR.neg (l5 j)))

theorem aT_nn (β : Q) (hβ : ratO.le ratR.zero β) (j : Nat) : ratO.le ratR.zero (aT k β j) :=
  ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ hβ (nP_nn k)) (l5_le j)

theorem aT_eq (β : Q) (j : Nat) : aT k β j = ratR.add (ratR.mul β (nP k)) (ratR.neg (ratR.mul (ratR.mul (cN ratR 4) (nP k)) (ratR.mul (ratR.mul (cN ratR 10) β) (LinkWSU2.cc (2 * (j + 29)))))) := by
  unfold aT l5
  rw [show cN ratR 40 = ratR.mul (cN ratR 4) (cN ratR 10) from SU2CharExp.cN_mul ratR 4 10]
  generalize nP k = p
  generalize LinkWSU2.cc (2 * (j + 29)) = c
  generalize cN ratR 4 = x
  generalize cN ratR 10 = y
  lib_ring

/-- the size used for the truncation error -/
def bW (β : Q) : Q := ratR.mul β (ratR.add (nP k) (cN ratR 100))

theorem bW_nn (β : Q) (hβ : ratO.le ratR.zero β) : ratO.le ratR.zero (bW k β) :=
  ratO.mul_nonneg _ _ hβ (UVRec.nn_add ratR ratO _ _ (nP_nn k) (B2Box.cN_nn ratR ratO one_nn 100))

end

/-- **the doubly twisted partition function from below, with a constant that does not depend on the side** -/
theorem two_low (i : Nat) (β : Q) (hβ : ratO.le ratR.zero β) (j m : Nat) :
    ratO.le (ratR.mul (ee (2 * m + 2) (aT (i + 1) β j)) (pwR ratR (haarSU2 (w0p 2 (2 * (j + 29)))) (nL (i + 1))))
      (ratR.add (ratR.mul (ee (2 * m + 2) (ratR.mul β (cN ratR 100))) (zt SU2 haarSU2 (sg FF) (i + 1) β (2 * m + 2))) (TT (bW (i + 1) β) (2 * m + 2))) := by
  obtain ⟨f1, f2, h1, h2, hd⟩ := exist i
  have wu := wb_un f1 f2 h1 h2 (i + 1)
  have hun := Vb_un (i + 1) (wb f1 f2 (i + 1)) wu
  have a := peak_gen (i + 1) (Vb (i + 1) (wb f1 f2 (i + 1))) hun
    (mpAdd (mpScale (ratR.mul (qN (factN (2 * m + 2))) (ee (2 * m + 2) (ratR.mul β (cN ratR 100)))) [] (Ep (YL SU2.N β (plqS (sg FF) (i + 1))) (2 * m + 2)))
      (mpScale (ratR.mul (qN (factN (2 * m + 2))) (TT (bW (i + 1) β) (2 * m + 2))) [] (mpC oneQ)))
    (ratR.mul β (nP (i + 1))) (ratR.mul (cN ratR 10) β) (j + 29) m (aT (i + 1) β j) (aT_eq (i + 1) β j) (aT_nn (i + 1) β hβ j) (fun rs hl hu => by
      refine ⟨_, act_two (i + 1) f1 f2 h1 h2 hd β hβ rs hl hu, ?_⟩
      rw [HaarGenE.evC_add SU2, HaarGenE.evC_scale0 SU2, HaarGenE.evC_scale0 SU2, ev_wt, show evC SU2.N (mpC oneQ) (cf (mv (Vb (i + 1) (wb f1 f2 (i + 1))) 0 rs)) = ratR.one from evP_C _ _]
      have s := RatLow.s2_ab (i + 1) (cf (mv (Vb (i + 1) (wb f1 f2 (i + 1))) 0 rs)) (by rw [len_cf, len_mv, hl]) (uc_cf _ (ul_mv _ hun rs 0 hu))
      have c0 := B2Box.cN_nn ratR ratO one_nn 100
      have P0 := nP_nn (i + 1)
      generalize Sg (i + 1) (cf (mv (Vb (i + 1) (wb f1 f2 (i + 1))) 0 rs)) = x at s ⊢
      have xs : ab ratR ratO (ratR.mul β x) (bW (i + 1) β) := RatLow.ab_mul β _ _ hβ
        ⟨UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ (UVRec.to_sub ratR ratO _ _ s.1) c0) (by lib_ring),
          UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ (UVRec.to_sub ratR ratO _ _ s.2) c0) (by lib_ring)⟩
      have xc : ab ratR ratO (ratR.mul β (cN ratR 100)) (bW (i + 1) β) := RatLow.ab_mul β _ _ hβ
        ⟨UVRec.of_cert ratR ratO _ _ _ P0 (by lib_ring), UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ (UVRec.nn_add ratR ratO _ _ c0 c0) P0) (by lib_ring)⟩
      have t := (sp (bW (i + 1) β) _ _ xc xs (2 * m + 2)).2
      have f0 := (ActLim.fact_cN_pos (2 * m + 2)).1
      refine UVRec.of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ f0 (UVRec.to_sub ratR ratO _ _ t)) ?_
      generalize ee (2 * m + 2) (ratR.add (ratR.mul β (cN ratR 100)) (ratR.mul β x)) = e1
      generalize ee (2 * m + 2) (ratR.mul β (cN ratR 100)) = e2
      generalize ee (2 * m + 2) (ratR.mul β x) = e3
      generalize TT (bW (i + 1) β) (2 * m + 2) = T
      generalize qN (factN (2 * m + 2)) = f
      lib_ring)
  rw [HaarGenS.integN_app, HaarGenS.integN_scale, HaarGenS.integN_scale, HaarGenE.integN_one SU2 haarSU2 HaarOKSU2.haar_ok, ExpGain.E_ex (aT (i + 1) β j) (2 * m + 2)] at a
  change ratO.le (ratR.mul (ratR.mul (qN (factN (2 * m + 2))) (ee (2 * m + 2) (aT (i + 1) β j))) _)
    (ratR.add (ratR.mul (ratR.mul (qN (factN (2 * m + 2))) (ee (2 * m + 2) (ratR.mul β (cN ratR 100)))) (zt SU2 haarSU2 (sg FF) (i + 1) β (2 * m + 2)))
      (ratR.mul (ratR.mul (qN (factN (2 * m + 2))) (TT (bW (i + 1) β) (2 * m + 2))) ratR.one)) at a
  apply UVRec.of_sub ratR ratO
  refine B2Box.nn_cancel ratR ratO _ _ (ActLim.fact_cN_pos (2 * m + 2)) (ratO.le_trans _ _ _ (UVRec.to_sub ratR ratO _ _ a) (R2aAbs.leq ratR ratO _ _ ?_))
  generalize ee (2 * m + 2) (aT (i + 1) β j) = e1
  generalize ee (2 * m + 2) (ratR.mul β (cN ratR 100)) = e2
  generalize zt SU2 haarSU2 (sg FF) (i + 1) β (2 * m + 2) = z
  generalize TT (bW (i + 1) β) (2 * m + 2) = T
  generalize qN (factN (2 * m + 2)) = f
  generalize pwR ratR (haarSU2 (w0p 2 (2 * (j + 29)))) (nL (i + 1)) = M
  lib_ring

end TwoLow

#print axioms TwoLow.int_Gl
#print axioms TwoLow.peak_gen
#print axioms TwoLow.act_two
#print axioms TwoLow.two_low
