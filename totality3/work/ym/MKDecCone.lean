/-
  ym/MKDecCone — T45, MK-dec: the 4D SU(2) Migdal–Kadanoff flow enters every strong-coupling cone, all characters at once.
    ref_bd        the coefficients of the two-slope reference T(q⁴) are at most (m+1) (q²)^{2m}
    below_zero    X ≼ B with B_0 = 1 gives X_m ≤ B_m X_0
    cone_enter    **for 0 < P0 < 1 and every ε > 0 (ε ≤ 1): every flow below the reference T(P0⁴) satisfies, after finitely many steps,
                  x_m ≤ (m+1) ε^m x_0 for all m**
    heat_enter    **in particular from the heat-kernel list with q = P0⁴, for every 0 < P0 < 1**
  Status: about the Migdal–Kadanoff list recursion, not the lattice measure.  Hypothesis: Archimedean.  Lean 4 core only, no axioms.
-/
import ym.MKDecPf

namespace MKDecCone

open YMChain LinkIntegral SU2Char HeatPair MKDecFlow MKHalf MKSplit TwoSlopeLow TwoSlopeSmall MKDecPf

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem ref_bd (h1 : O.le K.zero K.one) (P0 q : R) (L N m : Nat) (hq : O.le K.zero q) (hqP : O.le q P0) (hP1 : O.le P0 K.one) :
    O.le (co K (T K (K.mul (f4 K P0) (f4 K P0)) L (f4 K q) N) m) (K.mul (cN K (m + 1)) (pwR K (K.mul q q) (2 * m))) := by
  have hP0 := O.le_trans _ _ _ hq hqP
  have c := B2Box.cN_nn K O h1 (m + 1)
  have qq := O.mul_nonneg _ _ hq hq
  cases Nat.lt_or_ge m (N + 3) with
  | inl h =>
    rw [co_in K _ L _ N m h]
    have b := uu_bdP K O h1 (K.mul P0 P0) (K.mul q q) L qq (mul_mono K O _ _ _ _ hq hP0 hqP hqP) (mul_le_one K O h1 _ _ hP0 hP1 hP1) m
    unfold uu at b
    rw [f4_mul] at b
    exact N0CellC.mul_le_l K O _ _ _ c b
  | inr h =>
    rw [HeatLR.co_out K _ _ (by rw [len_T]; exact h)]
    exact O.mul_nonneg _ _ c (ThetaDup5.pw_nn K O _ qq h1 _)

theorem below_zero (X B : List R) (hB : ∀ m, O.le K.zero (co K B m)) (hB0 : co K B 0 = K.one) (h : FlowCmp.Below K O X B) (m : Nat) :
    O.le (co K X m) (K.mul (co K B m) (co K X 0)) := by
  obtain ⟨g, gd, _, gx⟩ := h
  have a : ∀ m, O.le (g m) (g 0) := fun m => by
    induction m with
    | zero => exact O.le_refl _
    | succ m ih => exact O.le_trans _ _ _ (gd m) ih
  rw [gx m, gx 0, hB0]
  refine O.le_trans _ _ _ (N0CellC.mul_le_l K O _ _ _ (hB m) (a m)) (R2aAbs.leq K O _ _ ?_)
  lib_ring

/-- **the flow enters every cone** -/
theorem cone_enter (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (harch : ∀ δ C : R, O.le K.zero δ → δ ≠ K.zero → ∃ n : Nat, ¬ O.le (K.mul (cN K n) δ) C) (P0 : R) (hP0 : O.le K.zero P0)
    (hPn : P0 ≠ K.zero) (hd : YMChain.Pos K O (K.add K.one (K.neg P0))) : ∃ L N1, L ≤ N1 ∧
    ∀ (N0 : Nat), N1 ≤ N0 → ∀ (X : List R), L1Full.Good K O X → FlowStep.ANoninc K O X → X.length = N0 + 1 + 2 →
      FlowCmp.Below K O X (T K (K.mul (f4 K P0) (f4 K P0)) L (f4 K P0) N0) → ∀ ε, YMChain.Pos K O ε → O.le ε K.one →
        ∃ k, ∀ m, O.le (co K (FlowIter.itX K O F X (N0 + 1) k) m)
          (K.mul (K.mul (cN K (m + 1)) (pwR K ε m)) (co K (FlowIter.itX K O F X (N0 + 1) k) 0)) := by
  have hP1 : O.le P0 K.one := VThetaLo.le_of_sub_nn K O _ _ hd.1
  obtain ⟨L, ζ, η, M, z0, zn, z1, e0, en, e1, hθ, G1, G2, hl⟩ := gains K O F h1 h10 harch P0 hP0 hd
  refine ⟨L, L + M, Nat.le_add_right _ _, fun N0 hN X hXg hXa hXl hb ε hε hε1 => ?_⟩
  have t0 := O.mul_nonneg _ _ e0 z0
  have t1 := mul_le_one K O h1 _ _ e0 e1 z1
  obtain ⟨k, hk⟩ := pw_small K O h1 harch (K.mul η ζ) ε t0 hθ hε
  refine ⟨k, fun m => ?_⟩
  have ⟨xg, _, _, xb⟩ := flow_half K O F h1 h10 P0 ζ η L N0 hP0 hPn hP1 (sq_pos K O h1 P0 hP0 hd) z0 zn z1 e0 en e1 G1 G2
    (Nat.le_trans (Nat.le_add_right _ _) hN) (hl N0 hN) X hXg hXa hXl hb k
  have ⟨q0, _, q1⟩ := pk_facts K O F h1 h10 P0 (K.mul η ζ) hP0 hPn t0 (FlowStep.mul_ne K O F h10 _ _ en zn) t1 k
  have w := AreaLower.pw_nn K O (K.mul η ζ) t0 h1 k
  have qk : O.le (K.mul (pwR K (K.mul η ζ) k) P0) ε :=
    O.le_trans _ _ _ (mul_mono K O _ _ _ _ w h1 (O.le_refl _) hP1) (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) hk)
  generalize K.mul (pwR K (K.mul η ζ) k) P0 = q at q0 q1 qk xb
  have cp := B2Box.cN_nn K O h1
  have rn : ∀ j, O.le K.zero (co K (T K (K.mul (f4 K P0) (f4 K P0)) L (f4 K q) (lev N0 k)) j) := fun j => by
    cases Nat.lt_or_ge j (lev N0 k + 3) with
    | inl h =>
      rw [co_in K _ L _ _ j h]
      have b := uu_nn K O h1 (K.mul P0 P0) (K.mul q q) L (O.mul_nonneg _ _ q0 q0) (mul_mono K O _ _ _ _ q0 hP0 q1 q1)
        (mul_le_one K O h1 _ _ hP0 hP1 hP1) j
      unfold uu at b
      rw [f4_mul] at b
      exact O.mul_nonneg _ _ (cp _) b
    | inr h =>
      rw [HeatLR.co_out K _ _ (by rw [len_T]; exact h)]
      exact O.le_refl _
  have r0 : co K (T K (K.mul (f4 K P0) (f4 K P0)) L (f4 K q) (lev N0 k)) 0 = K.one := by
    rw [co_in K _ L _ _ 0 (Nat.succ_pos _)]
    show K.mul (cN K 1) K.one = K.one
    rw [SU2CharExp.cN_one]
    lib_ring
  have a := below_zero K O _ _ rn r0 xb m
  have b := ref_bd K O h1 P0 q L (lev N0 k) m q0 q1 hP1
  -- (q²)^{2m} ≤ ε^m
  have qe : O.le q K.one := O.le_trans _ _ _ q1 hP1
  have qq0 := O.mul_nonneg _ _ q0 q0
  have qqe : O.le (K.mul q q) ε :=
    O.le_trans _ _ _ (mul_mono K O _ _ _ _ q0 h1 (O.le_refl _) qe) (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) qk)
  have p1 := ConeBound.pw_anti K O h1 (K.mul q q) qq0 (mul_le_one K O h1 _ _ q0 qe qe) (2 * m) m (by
    rw [show 2 * m = m + m by lib_nat]
    exact Nat.le_add_right _ _)
  have p2 := O.le_trans _ _ _ p1 (VTh3Lo.mono K O h1 _ ε qq0 qqe m)
  exact O.le_trans _ _ _ a (O.mul_le_mul_right _ _ _ (O.le_trans _ _ _ b (N0CellC.mul_le_l K O _ _ _ (cp _) p2)) (xg.1 0))

theorem below_refl (h1 : O.le K.zero K.one) (X : List R) : FlowCmp.Below K O X X :=
  ⟨fun _ => K.one, fun _ => O.le_refl _, fun _ => h1, fun k => by
    show co K X k = K.mul (co K X k) K.one
    lib_ring⟩

/-- **the flow from the heat kernel**: for every 0 < P0 < 1 the Migdal–Kadanoff flow that starts at the heat-kernel list
    x_m = (m+1) (P0⁴)^{m(m+2)} (cut at any length N0 + 3 with N0 ≥ N1) enters every cone after finitely many steps -/
theorem heat_enter (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (harch : ∀ δ C : R, O.le K.zero δ → δ ≠ K.zero → ∃ n : Nat, ¬ O.le (K.mul (cN K n) δ) C) (P0 : R) (hP0 : O.le K.zero P0)
    (hPn : P0 ≠ K.zero) (hd : YMChain.Pos K O (K.add K.one (K.neg P0))) : ∃ N1, ∀ (N0 : Nat), N1 ≤ N0 →
      ∀ ε, YMChain.Pos K O ε → O.le ε K.one →
        ∃ k, ∀ m, O.le (co K (FlowIter.itX K O F (HeatR.hl K (K.mul P0 P0) (N0 + 3)) (N0 + 1) k) m)
          (K.mul (K.mul (cN K (m + 1)) (pwR K ε m)) (co K (FlowIter.itX K O F (HeatR.hl K (K.mul P0 P0) (N0 + 3)) (N0 + 1) k) 0)) := by
  have hdd := sq_pos K O h1 P0 hP0 hd
  obtain ⟨L, N1, hLN, H⟩ := cone_enter K O F h1 h10 harch P0 hP0 hPn hd
  obtain ⟨M, hM⟩ := FlowAll.long_ex K O harch (K.mul P0 P0) hdd
  refine ⟨N1 + M, fun N0 hN ε hε hε1 => ?_⟩
  have n1 := Nat.le_trans (Nat.le_add_right N1 M) hN
  have hl := FlowAll.long_mono K O h1 _ hdd M (N0 + 1) (Nat.le_trans (Nat.le_trans (Nat.le_add_left M N1) hN) (Nat.le_succ _)) hM
  have e : T K (K.mul (f4 K P0) (f4 K P0)) L (f4 K P0) N0 = HeatR.hl K (K.mul P0 P0) (N0 + 3) := by
    rw [← f4_mul]
    exact HeatHalfJoin.heat_list K (K.mul P0 P0) L N0
  have s := start_ok K O F h1 h10 P0 hP0 hd hPn L N0 (Nat.le_trans hLN n1) hl
  have r := H N0 n1 _ s.1 s.2 (len_T K _ _ _ _) (below_refl K O h1 _) ε hε hε1
  rw [e] at r
  exact r

end MKDecCone

#print axioms MKDecCone.ref_bd
#print axioms MKDecCone.below_zero
#print axioms MKDecCone.cone_enter
#print axioms MKDecCone.heat_enter
