/-
  ym/WilsonStart — T45, MK-start: **the 4D SU(2) Migdal–Kadanoff flow from the Wilson weight enters every strong-coupling cone, at every β**.
    rT_top      beyond L the ratio of the two-slope list is P^(2L+3) b^i
    wl_belowT   the Wilson list lies below a two-slope list when its ratios do
    cone_of, enter_cone   ym/SlopeFlow.flow2 in the form of ym/MKDecCone: all characters at once
    wilson_enter  **for every T ≥ 1 there is N1 such that for every length N0 ≥ N1, every 0 < t ≤ T (β = 2t), every truncation K' ≥ 8T²+1 of
                the coefficients and every 0 < ε ≤ 1, some step k of the flow has x_m ≤ (m+1) ε^m x_0 for all m**
  Up to L the reference is a heat list with base close to 1; beyond L its second slope β is chosen after N0 (ym/PickSlope), so the whole
  Wilson list lies below it.  Status: a statement about the Migdal–Kadanoff list recursion, not about the lattice measure.
  Hypothesis on the ordered field: Archimedean.  Lean 4 core only, no axioms.
-/
import ym.SlopeFlow
import ym.PickSlope
import ym.LevelSq
import ym.MKDecCone

namespace WilsonStart

open YMChain LinkIntegral SU2Char HeatPair MKDecFlow MKHalf MKSplit HeatHalfJoin HeatLowPf TwoSlopeLow TwoSlopeSmall
open MKDecPf (sq_pos)
open MKDecCone (ref_bd below_zero)
open SlopeFlow (flow2 gains2 ref_good)
open TwoSlopeTail (rT_low)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem step_top (a b : R) : ∀ L i, MonoRef.step a b L (L + i) = b
  | 0, _ => rfl
  | L + 1, i => by
    rw [show L + 1 + i = L + i + 1 by lib_nat]
    exact step_top a b L i

theorem rT_top (b P : R) (L : Nat) : ∀ i, rT K b L P (L + i) = K.mul (pwR K b i) (pwR K P (2 * L + 3))
  | 0 => by
    show rT K b L P L = K.mul K.one _
    rw [rT_low K b P L L (Nat.le_refl _), K.one_mul]
  | i + 1 => by
    show K.mul (MonoRef.step (K.mul P P) b L (L + i)) (rT K b L P (L + i)) = K.mul (K.mul (pwR K b i) b) _
    rw [step_top, rT_top b P L i]
    lib_ring

section start
variable (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)

include h1 h10 in
/-- **the Wilson list below a two-slope list** -/
theorem wl_belowT (t : R) (ht0 : O.le K.zero t) (htne : t ≠ K.zero) (b p : R) (L Kk N : Nat) (gB : L1Full.Good K O (T K b L p N))
    (hr : ∀ m, m < N + 2 → O.le (WilsonTuranF.A K O F t (m + 1) (Kk + 1)) (K.mul (rT K b L p m) (WilsonTuranF.A K O F t m (Kk + 1)))) :
    FlowCmp.Below K O (WilsonCone.wl K O F t Kk (N + 3)) (T K b L p N) := by
  refine FlowCmp.ratio_formB K O F _ _ (N + 3) (by unfold WilsonCone.wl; exact MigdalCone.len_lmap _ 0 _) (len_T K _ _ _ _) gB
    (fun j => WilsonHalf.wl_nn K O F h1 h10 t ht0 htne Kk (N + 3) j) ?_
  intro m
  cases Nat.lt_or_ge (m + 1) (N + 3) with
  | inr h =>
    have z : co K (WilsonCone.wl K O F t Kk (N + 3)) (m + 1) = K.zero := by
      unfold WilsonCone.wl
      exact RatioStep.co_lmap_ge K _ _ 0 (m + 1) h
    rw [z, show K.mul K.zero (co K (T K b L p N) m) = K.zero by lib_ring]
    exact O.mul_nonneg _ _ (WilsonHalf.wl_nn K O F h1 h10 t ht0 htne Kk (N + 3) m) (gB.1 (m + 1))
  | inl h =>
    have u0 := gB.1 m
    have i0 := F.inv_pos _ (WilsonGood.cS_nn K O F h1 h10 t ht0 0 (Kk + 1)) (WilsonGood.c_ne K O F h1 h10 t ht0 htne 0 Kk)
    have w := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 (m + 2)) u0) i0)
      (UVRec.to_sub K O _ _ (hr m (Nat.lt_of_succ_lt_succ h)))
    refine UVRec.of_cert K O _ _ _ w ?_
    unfold WilsonCone.wl
    rw [RatioStep.co_lmap K _ _ 0 (m + 1) h, RatioStep.co_lmap K _ _ 0 m (Nat.lt_of_succ_lt h), Nat.zero_add, Nat.zero_add,
      WilsonTuranF.cS_eq K O F h1 h10 t (m + 1) (Kk + 1), WilsonTuranF.cS_eq K O F h1 h10 t m (Kk + 1), co_in K _ _ _ _ _ h, co_in K _ _ _ _ _ (Nat.lt_of_succ_lt h)]
    show _ = K.mul (K.mul (K.mul (cN K (m + 1 + 1)) _) _) _
    show K.add (K.mul _ (K.mul (cN K (m + 1 + 1)) (K.mul (rT K b L p m) (MonoRef.us K (rT K b L p) m)))) _ = _
    generalize WilsonTuranF.A K O F t (m + 1) (Kk + 1) = a1
    generalize WilsonTuranF.A K O F t m (Kk + 1) = a0
    generalize MonoRef.us K (rT K b L p) m = u
    generalize rT K b L p m = x
    generalize cN K (m + 1 + 1) = c2
    generalize cN K (m + 1) = c1
    generalize F.inv (SU2CharExp.cS K O F t 0 (Kk + 1)) = i
    lib_ring

include h1 h10 in
/-- every cone from the form of the flow -/
theorem cone_of (harch : ∀ δ C : R, O.le K.zero δ → δ ≠ K.zero → ∃ n : Nat, ¬ O.le (K.mul (cN K n) δ) C) (β pS ζ η : R) (L N0 : Nat)
    (hβ : YMChain.Pos K O β) (hβ1 : O.le β K.one) (hSβ : O.le pS β) (hS : YMChain.Pos K O pS) (S1 : O.le pS K.one)
    (z0 : O.le K.zero ζ) (zn : ζ ≠ K.zero) (z1 : O.le ζ K.one) (e0 : O.le K.zero η) (en : η ≠ K.zero) (e1 : O.le η K.one)
    (hθ : YMChain.Pos K O (K.add K.one (K.neg (K.mul η ζ)))) (X : List R)
    (flow : ∀ k, L1Full.Good K O (FlowIter.itX K O F X (N0 + 1) k) ∧ FlowCmp.Below K O (FlowIter.itX K O F X (N0 + 1) k)
      (T K (K.mul (f4 K β) (f4 K β)) L (f4 K (K.mul (pwR K (K.mul η ζ) k) pS)) (lev N0 k)))
    (ε : R) (hε : YMChain.Pos K O ε) (hε1 : O.le ε K.one) :
    ∃ k, ∀ m, O.le (co K (FlowIter.itX K O F X (N0 + 1) k) m)
      (K.mul (K.mul (cN K (m + 1)) (pwR K ε m)) (co K (FlowIter.itX K O F X (N0 + 1) k) 0)) := by
  have t0 := O.mul_nonneg _ _ e0 z0
  have t1 := mul_le_one K O h1 _ _ e0 e1 z1
  obtain ⟨k, hk⟩ := pw_small K O h1 harch (K.mul η ζ) ε t0 hθ hε
  refine ⟨k, fun m => ?_⟩
  have ⟨xg, xb⟩ := flow k
  have ⟨q0, _, q1⟩ := pk_facts K O F h1 h10 pS (K.mul η ζ) hS.1 hS.2 t0 (FlowStep.mul_ne K O F h10 _ _ en zn) t1 k
  have w := AreaLower.pw_nn K O (K.mul η ζ) t0 h1 k
  have qk : O.le (K.mul (pwR K (K.mul η ζ) k) pS) ε :=
    O.le_trans _ _ _ (mul_mono K O _ _ _ _ w h1 (O.le_refl _) S1) (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) hk)
  have q1 := O.le_trans _ _ _ q1 hSβ
  generalize K.mul (pwR K (K.mul η ζ) k) pS = q at q0 q1 qk xb
  have cp := B2Box.cN_nn K O h1
  have rn : ∀ j, O.le K.zero (co K (T K (K.mul (f4 K β) (f4 K β)) L (f4 K q) (lev N0 k)) j) := fun j => by
    cases Nat.lt_or_ge j (lev N0 k + 3) with
    | inl h =>
      rw [co_in K _ L _ _ j h]
      have b := uu_nn K O h1 (K.mul β β) (K.mul q q) L (O.mul_nonneg _ _ q0 q0) (mul_mono K O _ _ _ _ q0 hβ.1 q1 q1)
        (mul_le_one K O h1 _ _ hβ.1 hβ1 hβ1) j
      unfold uu at b
      rw [f4_mul] at b
      exact O.mul_nonneg _ _ (cp _) b
    | inr h =>
      rw [HeatLR.co_out K _ _ (by rw [len_T]; exact h)]
      exact O.le_refl _
  have r0 : co K (T K (K.mul (f4 K β) (f4 K β)) L (f4 K q) (lev N0 k)) 0 = K.one := by
    rw [co_in K _ L _ _ 0 (Nat.succ_pos _)]
    show K.mul (cN K 1) K.one = K.one
    rw [SU2CharExp.cN_one]
    lib_ring
  have a := below_zero K O _ _ rn r0 xb m
  have b := ref_bd K O h1 β q L (lev N0 k) m q0 q1 hβ1
  -- (q²)^{2m} ≤ ε^m
  have qe : O.le q K.one := O.le_trans _ _ _ q1 hβ1
  have qq0 := O.mul_nonneg _ _ q0 q0
  have qqe : O.le (K.mul q q) ε :=
    O.le_trans _ _ _ (mul_mono K O _ _ _ _ q0 h1 (O.le_refl _) qe) (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) qk)
  have p1 := ConeBound.pw_anti K O h1 (K.mul q q) qq0 (mul_le_one K O h1 _ _ q0 qe qe) (2 * m) m (by
    rw [show 2 * m = m + m by lib_nat]
    exact Nat.le_add_right _ _)
  have p2 := O.le_trans _ _ _ p1 (VTh3Lo.mono K O h1 _ ε qq0 qqe m)
  exact O.le_trans _ _ _ a (O.mul_le_mul_right _ _ _ (O.le_trans _ _ _ b (N0CellC.mul_le_l K O _ _ _ (cp _) p2)) (xg.1 0))


include F h1 h10 in
/-- **strong coupling after finitely many steps, with a second slope of our choice** -/
theorem enter_cone (harch : ∀ δ C : R, O.le K.zero δ → δ ≠ K.zero → ∃ n : Nat, ¬ O.le (K.mul (cN K n) δ) C) :
    ∃ C0 : Nat, ∀ (pS : R) (n : Nat), YMChain.Pos K O pS → YMChain.Pos K O (K.add K.one (K.neg pS)) →
      O.le (cN K (2 ^ (16 + 16))) (K.mul (cN K n) (K.add K.one (K.neg pS))) → ∀ (L : Nat), 16 * n + C0 ≤ L → 1 ≤ L →
      ∀ (β e : R) (M N0 : Nat), O.le pS β → O.le β K.one → 1 ≤ M → N0 + 1 = L + M →
      O.le (pwR K (K.mul β β) (4 * M)) e → O.le (K.add (K.mul e e) (K.mul e e)) (K.add K.one (K.neg (K.mul β β))) →
      ∀ (X : List R), L1Full.Good K O X → FlowStep.ANoninc K O X → X.length = N0 + 1 + 2 →
      FlowCmp.Below K O X (T K (K.mul (f4 K β) (f4 K β)) L (f4 K pS) N0) → ∀ ε, YMChain.Pos K O ε → O.le ε K.one →
        ∃ k, ∀ m, O.le (co K (FlowIter.itX K O F X (N0 + 1) k) m)
          (K.mul (K.mul (cN K (m + 1)) (pwR K ε m)) (co K (FlowIter.itX K O F X (N0 + 1) k) 0)) := by
  obtain ⟨C0, HC⟩ := LenLin.all_lin K O h1 h10 F harch
  refine ⟨C0, fun pS n hS hd hK L hL hL1 β e M N0 hSβ hβ1 hM hN hE hE2 X hXg hXa hXl hb ε hε hε1 => ?_⟩
  have S1 : O.le pS K.one := VThetaLo.le_of_sub_nn K O _ _ hd.1
  have ss := MKDecPf.sq_pos K O h1 pS hS.1 hd
  obtain ⟨μ2, hμ2, H2⟩ := HC pS n hS.1 hd hK
  obtain ⟨μ1, hμ1, H1⟩ := HC (K.mul pS pS) n (O.mul_nonneg _ _ hS.1 hS.1) ss
    (O.le_trans _ _ _ hK (N0CellC.mul_le_l K O _ _ _ (B2Box.cN_nn K O h1 n) (WindowLin.one_sq K O pS hS.1 S1)))
  obtain ⟨ζ, η, z0, zn, z1, e0, en, e1, hθ, G⟩ := gains2 K O F h1 h10 pS μ1 μ2 L hμ1 hμ2
    (fun bb P m N a b c d g => H1 bb P L m N a b c d hL g) (fun bb P m N a b c d g => H2 bb P L m N a b c d hL g) hS.1
  have ⟨G1, G2⟩ := G β hSβ hβ1
  have hβ : YMChain.Pos K O β := ⟨O.le_trans _ _ _ hS.1 hSβ, fun z => hS.2 (O.le_antisymm _ _ (by rw [← z]; exact hSβ) hS.1)⟩
  have fl := flow2 K O F h1 h10 β e pS ζ η M L hβ hβ1 hSβ hS hE hE2 hM hL1 z0 zn z1 e0 en e1 G1 G2 N0 hN X hXg hXa hXl hb
  exact cone_of K O F h1 h10 harch β pS ζ η L N0 hβ hβ1 hSβ hS S1 z0 zn z1 e0 en e1 hθ X (fun k => ⟨(fl k).1, (fl k).2.2.2⟩) ε hε hε1


include F h1 h10 in
/-- **strong coupling from the Wilson weight, at every β = 2t, t ≤ T** -/
theorem wilson_enter (harch : ∀ δ C : R, O.le K.zero δ → δ ≠ K.zero → ∃ n : Nat, ¬ O.le (K.mul (cN K n) δ) C) (T0 : Nat) (hT : 1 ≤ T0) :
    ∃ N1 : Nat, ∀ N0, N1 ≤ N0 → ∀ (t : R) (K' : Nat), O.le K.zero t → t ≠ K.zero → O.le t (cN K T0) → 8 * (T0 * T0) + 1 ≤ K' →
      ∀ ε, YMChain.Pos K O ε → O.le ε K.one →
        ∃ k, ∀ m, O.le (co K (FlowIter.itX K O F (WilsonCone.wl K O F t (K' + 1) (N0 + 3)) (N0 + 1) k) m)
          (K.mul (K.mul (cN K (m + 1)) (pwR K ε m)) (co K (FlowIter.itX K O F (WilsonCone.wl K O F t (K' + 1) (N0 + 3)) (N0 + 1) k) 0)) := by
  obtain ⟨C0, HC⟩ := enter_cone K O F h1 h10 harch
  obtain ⟨w, hw⟩ : ∃ w, w = 2 ^ (16 + 16) := ⟨_, rfl⟩
  have w1 : 1 ≤ w := by rw [hw]; exact LevelPick.one_pw 2 (by decide) _
  rw [← hw] at HC
  obtain ⟨X, hX⟩ : ∃ X, X = 256 * w + (2 * C0 + 3) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = 2 ^ X := ⟨_, rfl⟩
  have G1 : 1 ≤ G := by rw [hG]; exact LevelPick.one_pw 2 (by decide) _
  obtain ⟨j, hj⟩ : ∃ j, j = T0 * (4 * T0 + 1) * G := ⟨_, rfl⟩
  have j1 : 1 ≤ j := by
    rw [hj]
    exact Nat.mul_le_mul (Nat.mul_le_mul hT (Nat.succ_le_succ (Nat.zero_le _))) G1
  have p1 : YMChain.Pos K O K.one := ⟨h1, h10⟩
  have p2 := B2Box.pos_succ K O h1 h10 1
  obtain ⟨h, hh, e2⟩ := pdiv K O h10 F K.one (cN K 2) p1 p2
  have eh : K.add h h = K.one := by
    rw [← e2]
    show _ = K.mul (K.add K.one (K.add K.one K.zero)) h
    lib_ring
  have pD := SU2CharExp.pos_of_ge_one K O h1 h10 (4 * (2 * j)) (Nat.mul_le_mul (show 1 ≤ 4 by decide) (Nat.mul_le_mul (show 1 ≤ 2 by decide) j1))
  obtain ⟨y, hy, ey⟩ := pdiv K O h10 F K.one (cN K (4 * (2 * j))) p1 pD
  have yh : O.le y h := by
    have a := O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 2 (4 * (2 * j)) (Nat.le_trans (by decide) (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left 2 j1)))) hy.1
    rw [ey] at a
    apply VThetaLo.le_of_sub_nn K O
    apply B2Box.nn_cancel K O _ _ p2
    refine O.le_trans _ _ _ (UVRec.to_sub K O _ _ a) (R2aAbs.leq K O _ _ ?_)
    generalize cN K 2 = c at e2 ⊢
    rw [show K.mul c (K.add h (K.neg y)) = K.add (K.mul c h) (K.neg (K.mul c y)) by lib_ring, e2]
  obtain ⟨pS, hpe⟩ : ∃ pS, pS = K.add K.one (K.neg y) := ⟨_, rfl⟩
  have hp' : K.add K.one (K.neg pS) = y := by rw [hpe]; lib_ring
  have hhS : O.le h pS := UVRec.of_cert K O _ _ _ (UVRec.to_sub K O _ _ yh) (by rw [hpe, ← eh]; lib_ring)
  have hS : YMChain.Pos K O pS := ⟨O.le_trans _ _ _ hh.1 hhS, fun z => hh.2 (O.le_antisymm _ _ (by rw [← z]; exact hhS) hh.1)⟩
  have S1 : O.le pS K.one := UVRec.of_cert K O _ _ _ hy.1 hp'
  have hd : YMChain.Pos K O (K.add K.one (K.neg pS)) := by rw [hp']; exact hy
  have S2 := mul_le_one K O h1 _ _ hS.1 S1 S1
  have ss := O.mul_nonneg _ _ hS.1 hS.1
  have hP := f4_nn K O pS hS.1
  have hP1 : O.le (f4 K pS) K.one := mul_le_one K O h1 _ _ ss S2 S2
  -- D (1 − P) ≤ 1, D = 2 j
  have hD : O.le (K.mul (cN K (2 * j)) (K.add K.one (K.neg (f4 K pS)))) K.one := by
    have a := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 (2 * j)) (O.mul_nonneg _ _ (O.mul_nonneg _ _ hy.1 hy.1)
      (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ ss (UVRec.nn_add K O _ _ hS.1 hS.1)) (B2Box.cN_nn K O h1 3)))
    refine UVRec.of_cert K O _ _ _ a ?_
    rw [SU2CharExp.cN_mul K 4 (2 * j)] at ey
    rw [hpe]
    generalize cN K (2 * j) = d at ey ⊢
    have q : K.mul d (K.add K.one (K.neg (f4 K (K.add K.one (K.neg y))))) = K.add (K.mul (K.mul (cN K 4) d) y)
        (K.neg (K.mul d (K.mul (K.mul y y) (K.add (K.add (K.mul (K.add K.one (K.neg y)) (K.add K.one (K.neg y)))
          (K.add (K.add K.one (K.neg y)) (K.add K.one (K.neg y)))) (cN K 3))))) := by
      unfold f4 cN
      ring_z
    rw [q, ey]
    lib_ring
  have hn : O.le (cN K w) (K.mul (cN K (w * (4 * (2 * j)))) (K.add K.one (K.neg pS))) := by
    refine R2aAbs.leq K O _ _ ?_
    rw [hp', SU2CharExp.cN_mul K w, show K.mul (K.mul (cN K w) (cN K (4 * (2 * j)))) y = K.mul (cN K w) (K.mul (cN K (4 * (2 * j))) y) by lib_ring, ey]
    lib_ring
  obtain ⟨L, hL⟩ : ∃ L, L = 16 * (w * (4 * (2 * j))) + C0 := ⟨_, rfl⟩
  have big : 4 * j ≤ L := by
    rw [hL]
    refine Nat.le_trans ?_ (Nat.le_add_right _ _)
    rw [show 16 * (w * (4 * (2 * j))) = w * (128 * j) by lib_nat]
    have a := Nat.mul_le_mul w1 (Nat.mul_le_mul (show 4 ≤ 128 by decide) (Nat.le_refl j))
    rw [Nat.one_mul] at a
    exact a
  have L1 : 1 ≤ L := Nat.le_trans (Nat.mul_le_mul (show 1 ≤ 4 by decide) j1) big
  -- 1 ≤ G P^(2L+3)
  have gP : O.le K.one (K.mul (cN K G) (pwR K (f4 K pS) (2 * L + 3))) := by
    have a := HeatExp.half_b K O h1 h hh.1 eh (f4 K pS) hP hP1 j hD
    have b := TuranAll.pw_mono K O h1 _ _ hh.1 a X
    rw [WindowLin.pw_pw] at b
    have c := ConeBound.pw_anti K O h1 _ hP hP1 (j * X) (2 * L + 3) (by
      rw [hL, hX, show 2 * (16 * (w * (4 * (2 * j))) + C0) + 3 = 256 * w * j + (2 * C0 + 3) by lib_nat, show j * (256 * w + (2 * C0 + 3)) = 256 * w * j + j * (2 * C0 + 3) by lib_nat]
      have a := Nat.mul_le_mul j1 (Nat.le_refl (2 * C0 + 3))
      rw [Nat.one_mul] at a
      exact Nat.add_le_add_left a _)
    have d := N0CellC.mul_le_l K O _ _ _ (B2Box.cN_nn K O h1 G) (O.le_trans _ _ _ b c)
    refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) d
    rw [hG, UpperRat.pw_c, ← GKS2.pwR_mul, e2]
    exact (LinkIntegral.pw_one' K X).symm
  obtain ⟨M1, HM⟩ := PickSlope.pick_slope K O F h1 h10 (2 * (2 * j)) (Nat.mul_le_mul (show 1 ≤ 2 by decide) (Nat.mul_le_mul (show 1 ≤ 2 by decide) j1))
  refine ⟨L + M1 + 4 * (T0 * T0), fun N0 hN0 t K' ht0 htne ht hK ε hε hε1 => ?_⟩
  obtain ⟨d, hdN⟩ := VQChunk.le_ex hN0
  have hN : N0 + 1 = L + (M1 + 4 * (T0 * T0) + d + 1) := by rw [hdN]; lib_nat
  have hM1 : M1 ≤ M1 + 4 * (T0 * T0) + d + 1 := by
    rw [show M1 + 4 * (T0 * T0) + d + 1 = M1 + (4 * (T0 * T0) + d + 1) by lib_nat]
    exact Nat.le_add_right _ _
  have M0 : 1 ≤ M1 + 4 * (T0 * T0) + d + 1 := Nat.succ_le_succ (Nat.zero_le _)
  generalize M1 + 4 * (T0 * T0) + d + 1 = M at hN hM1 M0
  obtain ⟨β, e, hβ, hβ1, hβd, hE, hE2, HI⟩ := HM M hM1
  -- pS ≤ β
  have hSβ : O.le pS β := by
    apply VThetaLo.le_of_sub_nn K O
    apply B2Box.nn_cancel K O _ _ pD
    have a := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 (3 * (4 * (2 * j)))) (UVRec.to_sub K O _ _ hβ1)
    refine O.le_trans _ _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ hβd) a) (R2aAbs.leq K O _ _ ?_)
    rw [hpe, show 8 * (2 * (2 * j)) = 4 * (2 * j) + 3 * (4 * (2 * j)) by lib_nat, SU2Char.cN_add]
    generalize cN K (3 * (4 * (2 * j))) = c3
    generalize cN K (4 * (2 * j)) = c at ey ⊢
    rw [show K.mul c (K.add β (K.neg (K.add K.one (K.neg y)))) = K.add (K.mul c y) (K.neg (K.mul c (K.add K.one (K.neg β)))) by lib_ring, ey]
    lib_ring
  have ⟨gR, _⟩ := ref_good K O F h1 h10 β e M L hβ hβ1 hE hE2 M0 L1 pS hS hSβ N0 M hN (Nat.le_refl _)
  have bd := WilsonFlowBig.tN_bounds K O h1 T0 t ht0 ht
  have TT : 1 ≤ T0 * T0 := Nat.mul_le_mul hT hT
  have a1 : T0 ≤ T0 * T0 := by
    have z := Nat.mul_le_mul (Nat.le_refl T0) hT
    rw [Nat.mul_one] at z
    exact z
  have a2 : T0 + T0 ≤ K' + 1 + 2 := by
    refine Nat.le_trans (Nat.add_le_add a1 a1) (Nat.le_trans ?_ (Nat.le_trans hK (Nat.le_add_right K' 3)))
    rw [show 8 * (T0 * T0) + 1 = T0 * T0 + T0 * T0 + (6 * (T0 * T0) + 1) by lib_nat]
    exact Nat.le_add_right _ _
  have hLen : 4 * (T0 * T0) + 1 ≤ N0 + 3 := by
    refine Nat.succ_le_succ (Nat.le_trans (Nat.le_trans (Nat.le_add_left _ (L + M1)) hN0) (Nat.le_add_right N0 2))
  have wg := WilsonGoodAll.wl_good_all K O F h1 h10 t ht0 htne (T0 * T0) TT bd.1 K' (N0 + 3) hK hLen
  have wa := WilsonFlowBig.wl_anoninc_big K O F h1 h10 t ht0 htne (K' + 1) (N0 + 3) (O.le_trans _ _ _ bd.2 (SU2CharExp.cN_mono K O h1 _ _ a2))
  have wlen : (WilsonCone.wl K O F t (K' + 1) (N0 + 3)).length = N0 + 1 + 2 := by
    unfold WilsonCone.wl
    exact WilsonGood.len_lmap _ 0 (N0 + 3)
  refine HC pS (w * (4 * (2 * j))) hS hd hn L (Nat.le_of_eq hL.symm) L1 β e M N0 hSβ hβ1 M0 hN hE hE2 _ wg wa wlen
    (wl_belowT K O F h1 h10 t ht0 htne _ _ L (K' + 1) N0 gR (fun m hm => ?_)) ε hε hε1
  cases Nat.lt_or_ge L m with
  | inr g =>
    -- the heat part
    rw [rT_low K _ _ L m g, show 2 * m + 3 = m + m + 3 by lib_nat]
    obtain ⟨i, hi⟩ := VQChunk.le_ex hK
    have eK : K' + 1 + 1 = 8 * (T0 * T0) + (i + 2) + 1 := by rw [hi]; lib_nat
    rw [eK]
    refine LevelSq.ratio_le2 K O F h1 h10 t ht0 htne T0 (T0 * T0) (i + 2) ht TT bd.1 ?_ (f4 K pS) hP hP1 (2 * j) G hD G1
      (Nat.le_of_eq (by rw [hj])) m ?_
    · refine O.le_trans _ _ _ bd.2 (SU2CharExp.cN_mono K O h1 _ _ (Nat.le_trans a2 (Nat.le_of_eq ?_)))
      rw [hi]
      lib_nat
    · refine O.le_trans _ _ _ gP (N0CellC.mul_le_l K O _ _ _ (B2Box.cN_nn K O h1 G) (ConeBound.pw_anti K O h1 _ hP hP1 _ _ ?_))
      rw [show m + m + 3 = 2 * m + 3 by lib_nat]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 g) 3
  | inl g =>
    -- the second slope
    obtain ⟨i, hi⟩ := VQChunk.le_ex (Nat.le_of_lt g)
    have iM : i ≤ M := by
      have a := Nat.le_of_lt_succ hm
      rw [hN, hi] at a
      exact PickSlope.mul_canc 1 _ _ (Nat.le_refl 1) (by
        rw [Nat.one_mul, Nat.one_mul]
        cases Nat.lt_or_ge M i with
        | inr q => exact q
        | inl q => exact absurd (Nat.le_trans (Nat.add_lt_add_left q L) a) (Nat.not_succ_le_self _))
    have q := HI i L (T0 * G) iM (Nat.le_trans (Nat.le_of_eq (by lib_nat)) big) (by
      rw [hj, show 2 * (2 * (T0 * (4 * T0 + 1) * G)) = 4 * (T0 * G) + 16 * (T0 * (T0 * G)) by lib_nat]
      exact Nat.le_add_right _ _)
    subst hi
    have r := WilsonGood.A_ratio K O F h1 h10 t ht0 (L + i) (K' + 1 + 1)
    have n0 := WilsonFar.A_nn K O F h1 h10 t ht0 (L + i) (K' + 1 + 1)
    have pn := ThetaDup5.pw_nn K O _ hP h1 (2 * L + 3)
    have pm : YMChain.Pos K O (cN K (L + i + 2)) := SU2CharExp.pos_of_ge_one K O h1 h10 _ (Nat.succ_le_succ (Nat.zero_le _))
    rw [rT_top, SlopeFlow.p8, WindowLin.pw_pw]
    rw [SU2CharExp.cN_mul, show i + L + 2 = L + i + 2 by lib_nat] at q
    have w1 := O.mul_nonneg _ _ n0 (UVRec.to_sub K O _ _ ht)
    have w2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 T0) n0) (UVRec.to_sub K O _ _ gP)
    have w3 := O.mul_nonneg _ _ (O.mul_nonneg _ _ pn n0) (UVRec.to_sub K O _ _ q)
    apply VThetaLo.le_of_sub_nn K O
    apply B2Box.nn_cancel K O _ _ pm
    refine O.le_trans _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ r) w1) w2) w3)
      (R2aAbs.leq K O _ _ ?_)
    generalize WilsonTuranF.A K O F t (L + i + 1) (K' + 1 + 1) = a1
    generalize WilsonTuranF.A K O F t (L + i) (K' + 1 + 1) = a0
    generalize pwR K (f4 K pS) (2 * L + 3) = x
    generalize pwR K (K.mul β β) (4 * i) = v
    generalize cN K (L + i + 2) = n
    generalize cN K T0 = u
    generalize cN K G = g
    lib_ring

end start

end WilsonStart

#print axioms WilsonStart.rT_top
#print axioms WilsonStart.wl_belowT
#print axioms WilsonStart.cone_of
#print axioms WilsonStart.enter_cone
#print axioms WilsonStart.wilson_enter
