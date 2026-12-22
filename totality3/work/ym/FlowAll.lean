/-
  ym/FlowAll — T45, G56b–d (heat-lr-mk, heat-lr-mk-iter) for every 0 < P < 1: one Migdal–Kadanoff step keeps a v-good
  weight below the heat list K_q (q = P⁴), and the 4D MK flow from the heat-kernel weight stays in the class at every step,
  for truncation lengths M + 2 with M·(1 − P)² ≥ 1 (Flow95 had 20P ≤ 19 and M ≥ 12).
    long_ex     such M exist (Archimedean)
    edge        n²·P^(4n) ≤ 1 when n(1 − P)² ≥ 1  (from n(1 − P)P^n ≤ 1)
    heat_good1  the heat lists with q² = P^(e+4) are v-good at every such length (HeatGoodL.heat_goodL)
    first_step1, two_products1, mk_class1, flow_iter1, flow_heat1   the steps of Flow95 with VLrClose.lr_upper_all5
  Hypotheses on the ordered field: Archimedean, and a = 0 or a ≠ 0 decided (as in VUDecAll.dec).
  Lean 4 core only, no axioms.
-/
import ym.HeatGoodL
import ym.VLrClose
import ym.Flow8

namespace FlowAll

open YMChain LinkIntegral SU2Char QBinom HeatPair MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the length condition M·(1 − P)² ≥ 1 -/
def Long (P : R) (M : Nat) : Prop :=
  O.le K.one (K.mul (cN K M) (K.mul (K.add K.one (K.neg P)) (K.add K.one (K.neg P))))

theorem pw_anti (h1 : O.le K.zero K.one) (P : R) (hP0 : O.le K.zero P) (hP1 : O.le P K.one) (a b : Nat) :
    O.le (pwR K P (a + b)) (pwR K P a) := by
  rw [DiagStep.pw_split K P a b (a + b) rfl]
  have t := N0CellC.mul_le_l K O _ _ _ (AreaLower.pw_nn K O P hP0 h1 a) (Tail.pw_le_one K O h1 P hP0 hP1 b)
  exact O.le_trans _ _ _ t (N0Close.le_eq K O _ _ (by generalize pwR K P a = u; lib_ring))

theorem long_mono (h1 : O.le K.zero K.one) (P : R) (hd : YMChain.Pos K O (K.add K.one (K.neg P))) (M M' : Nat) (h : M ≤ M')
    (hM : Long K O P M) : Long K O P M' :=
  O.le_trans _ _ _ hM (O.mul_le_mul_right _ _ _ (SU2CharExp.cN_mono K O h1 _ _ h) (O.mul_nonneg _ _ hd.1 hd.1))

/-- the length condition holds for some M (hence for every larger one, long_mono) -/
theorem long_ex (harch : ∀ δ C : R, O.le K.zero δ → δ ≠ K.zero → ∃ n : Nat, ¬ O.le (K.mul (cN K n) δ) C)
    (P : R) (hd : YMChain.Pos K O (K.add K.one (K.neg P))) : ∃ M, Long K O P M := by
  have d2 := B2Box.pos_mul K O _ _ hd hd
  obtain ⟨N, hN⟩ := harch _ K.one d2.1 d2.2
  cases O.le_total K.one (K.mul (cN K N) (K.mul (K.add K.one (K.neg P)) (K.add K.one (K.neg P)))) with
  | inl a => exact ⟨N, a⟩
  | inr a => exact absurd a hN

/-- n²·P^(4n) ≤ 1 when n(1 − P)² ≥ 1 -/
theorem edge (h1 : O.le K.zero K.one) (P : R) (hP0 : O.le K.zero P) (hd : YMChain.Pos K O (K.add K.one (K.neg P))) (n : Nat)
    (hn : Long K O P n) : O.le (K.mul (cN K (n * n)) (pwR K P (4 * n))) K.one := by
  have hP1 : O.le P K.one := VThetaLo.le_of_sub_nn K O _ _ hd.1
  have g := VTailEv.geo K O h1 P hP0 hP1 n
  have x0 := AreaLower.pw_nn K O P hP0 h1 n
  have n0 := SU2CharExp.cN_nn K O h1 n
  have e4 : pwR K P (4 * n) = K.mul (K.mul (pwR K P n) (pwR K P n)) (K.mul (pwR K P n) (pwR K P n)) := by
    rw [DiagStep.pw_split K P (n + n) (n + n) (4 * n) (by lib_nat), DiagStep.pw_split K P n n (n + n) rfl]
  unfold Long at hn
  rw [e4, SU2CharExp.cN_mul K n n]
  generalize pwR K P n = x at g x0 ⊢
  generalize cN K n = m at g n0 hn ⊢
  have d0 := hd.1
  generalize K.add K.one (K.neg P) = d at g d0 hn
  have y0 : O.le K.zero (K.mul (K.mul m d) x) := O.mul_nonneg _ _ (O.mul_nonneg _ _ n0 d0) x0
  have y1 : O.le (K.mul (K.mul m d) x) K.one := by
    refine O.le_trans _ _ _ g (VGgCore.lby K O _ _ _ x0 (by lib_ring))
  have ysq := VTh4x.le_mul2 K O _ _ _ _ y0 h1 y1 y1 y0
  have z0 : O.le K.zero (K.mul m (K.mul x x)) := O.mul_nonneg _ _ n0 (O.mul_nonneg _ _ x0 x0)
  have z1 : O.le (K.mul m (K.mul x x)) K.one := by
    have t := O.mul_le_mul_right _ _ _ hn z0
    refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.le_trans _ _ _ t (O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_)
      (O.le_trans _ _ _ ysq (R2aAbs.leq K O _ _ (by lib_ring)))))
    lib_ring
  have zsq := VTh4x.le_mul2 K O _ _ _ _ z0 h1 z1 z1 z0
  exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.le_trans _ _ _ zsq (R2aAbs.leq K O _ _ (by lib_ring)))

/-- a heat list whose square parameter is P^{e+4} is v-good at every length M + 2, M(1 − P)² ≥ 1 -/
theorem heat_good1 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (P : R) (hP0 : O.le K.zero P)
    (hd : YMChain.Pos K O (K.add K.one (K.neg P))) (q : R) (hq0 : O.le K.zero q) (hqne : q ≠ K.zero) (e : Nat)
    (he : pwR K q 2 = pwR K P (e + 4)) (M : Nat) (hM : Long K O P M) : L1Full.Good K O (HeatDec.heat K q 0 (M + 2)) := by
  have hP1 : O.le P K.one := VThetaLo.le_of_sub_nn K O _ _ hd.1
  have hQ1 : O.le (pwR K q 2) K.one := by rw [he]; exact Tail.pw_le_one K O h1 P hP0 hP1 _
  cases M with
  | zero =>
    unfold Long at hM
    exact absurd (O.le_antisymm _ _ (O.le_trans _ _ _ hM (R2aAbs.leq K O _ _ (by
      show K.mul K.zero _ = K.zero
      lib_ring))) h1) h10
  | succ m =>
    refine HeatGoodL.heat_goodL K O h1 h10 q hq0 hQ1 hqne m ?_
    rw [he, Migdal.pw_pw K P (e + 4) (2 * m + 5), show (e + 4) * (2 * m + 5) = 4 * (m + 3) + (4 * m + 8 + e * (2 * m + 5)) by lib_nat]
    have a := N0CellC.mul_le_l K O _ _ _ (SU2CharExp.cN_nn K O h1 ((m + 3) * (m + 3))) (pw_anti K O h1 P hP0 hP1 (4 * (m + 3)) (4 * m + 8 + e * (2 * m + 5)))
    exact O.le_trans _ _ _ a (edge K O h1 P hP0 hd (m + 3) (long_mono K O h1 P hd (m + 1) (m + 3) (Nat.le_add_right _ 2) hM))

/-- 1 − P² ≥ 1 − P > 0 and the length condition passes from P to P² -/
theorem sq_long (h1 : O.le K.zero K.one) (P : R) (hP0 : O.le K.zero P) (hd : YMChain.Pos K O (K.add K.one (K.neg P))) :
    YMChain.Pos K O (K.add K.one (K.neg (pwR K P 2))) ∧ ∀ M, Long K O P M → Long K O (pwR K P 2) M := by
  have e : K.add K.one (K.neg (pwR K P 2)) = K.add (K.mul P (K.add K.one (K.neg P))) (K.add K.one (K.neg P)) := by
    show K.add K.one (K.neg (K.mul (K.mul K.one P) P)) = _
    lib_ring
  have p := O.mul_nonneg _ _ hP0 hd.1
  have q : O.le K.zero (K.add (K.mul P (K.add K.one (K.neg P))) (K.add K.one (K.neg P))) := HeatGoodL.add_nn K O _ _ p hd.1
  have l : O.le (K.add K.one (K.neg P)) (K.add (K.mul P (K.add K.one (K.neg P))) (K.add K.one (K.neg P))) :=
    VGgCore.lby K O _ _ _ p (by lib_ring)
  constructor
  · rw [e]; exact ⟨q, DiagRho.add_ne K O _ _ p hd.1 hd.2⟩
  · intro M hM
    unfold Long at hM ⊢
    rw [e]
    exact O.le_trans _ _ _ hM (N0CellC.mul_le_l K O _ _ _ (SU2CharExp.cN_nn K O h1 M) (VTh4x.le_mul2 K O _ _ _ _ hd.1 q l l hd.1))

/-- **G60 (a) for 0 < Q < 1**: one product of a weight below K_{Q²} lies below K_Q, at every level (length M + 2, M(1 − Q)² ≥ 1) -/
theorem first_step1 (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero)
    (harch : ∀ δ C : R, O.le K.zero δ → δ ≠ K.zero → ∃ n : Nat, ¬ O.le (K.mul (cN K n) δ) C) (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hQne : Q ≠ K.zero) (hd : YMChain.Pos K O (K.add K.one (K.neg Q)))
    (Xl : List R) (hXg : L1Full.Good K O Xl) (M : Nat) (hX : Xl.length = M + 2) (hM : Long K O Q M)
    (g : Nat → R) (hg : ∀ m, O.le (g (m + 1)) (g m)) (hg0 : ∀ m, O.le K.zero (g m))
    (hxy : ∀ k, co K Xl k = K.mul (co K (HeatDec.heat K (pwR K Q 2) 0 (M + 2)) k) (g k)) (n : Nat) :
    DecLR.LRat K O (cgc K Xl Xl) (HeatLRUpperK.kQ K Q) n := by
  have ⟨xb, _, _, _⟩ := hXg
  have hQ1 : O.le Q K.one := VThetaLo.le_of_sub_nn K O _ _ hd.1
  have q0 := AreaLower.pw_nn K O Q hQ0 h1 2
  have qne := HeatGood.pw_ne K O h1 Q hQ0 hQne h10 2
  have hGood := heat_good1 K O h1 h10 Q hQ0 hd (pwR K Q 2) q0 qne 0
    (by rw [Migdal.pw_pw K Q 2 2]) M hM
  have Cnn := fun t => SecondRingA1.C_nn K O h1 (SecondRingC1.hH K Q) (SecondRingC1.hH_nn K O h1 Q hQ0) (M + 2) t
  have xxn := fun t => HeatL1All.cgc_nn K O Xl Xl (M + 1) hX xb xb t
  cases Nat.lt_or_ge (n + 1) (2 * M + 3) with
  | inl h =>
    have h1' := HeatL1All.l1_all K O F Xl _ hXg hGood M hX (SecondRing.len_heat K (pwR K Q 2) (M + 2) 0) g hg hg0 hxy n
    rw [HeatFirstStep.heat_C, HeatFirstStep.heat_C] at h1'
    exact HeatFirstStep.lr_at K O (cgc K Xl Xl) (SecondRingC1.C K (SecondRingC1.hH K Q) (M + 2)) (HeatLRUpperK.kQ K Q) n
      (Cnn n) (Cnn (n + 1))
      (HeatFirstStep.C_ne K O h1 h10 Q hQ0 hQne M n (Nat.le_of_succ_le (Nat.le_of_lt_succ h)))
      (HeatFirstStep.C_ne K O h1 h10 Q hQ0 hQne M (n + 1) (Nat.le_of_lt_succ h))
      (xxn n) (HeatLRUpperK.kQ_nn K O Q h1 hQ0 n) h1'
      (VLrClose.lr_upper_all5 K O h1 h10 hdec harch F Q hQ0 hQne hd n (M + 2))
  | inr h =>
    unfold DecLR.LRat
    rw [L1Full.cgc_far K Xl M hX (n + 1) h, show K.mul K.zero (HeatLRUpperK.kQ K Q n) = K.zero by lib_ring]
    exact O.mul_nonneg _ _ (xxn n) (HeatLRUpperK.kQ_nn K O Q h1 hQ0 (n + 1))

theorem len2 (M : Nat) : M ≤ 2 * M + 1 :=
  Nat.le_trans (Nat.le_add_right M (M + 1)) (Nat.le_of_eq (by lib_nat))

/-- two bond-moving products for 0 < P < 1 -/
theorem two_products1 (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero)
    (harch : ∀ δ C : R, O.le K.zero δ → δ ≠ K.zero → ∃ n : Nat, ¬ O.le (K.mul (cN K n) δ) C) (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (P : R) (hP0 : O.le K.zero P)
    (hPne : P ≠ K.zero) (hd : YMChain.Pos K O (K.add K.one (K.neg P)))
    (Xl : List R) (hXg : L1Full.Good K O Xl) (M : Nat) (hX : Xl.length = M + 2) (hM : Long K O P M)
    (g : Nat → R) (hg : ∀ m, O.le (g (m + 1)) (g m)) (hg0 : ∀ m, O.le K.zero (g m))
    (hxy : ∀ k, co K Xl k = K.mul (co K (HeatDec.heat K (pwR K (pwR K P 2) 2) 0 (M + 2)) k) (g k)) (n : Nat) :
    DecLR.LRat K O (cgc K (L1Full.prodL K Xl M) (L1Full.prodL K Xl M)) (HeatLRUpperK.kQ K P) n := by
  have nn := fun k => SU2CharExp.cN_nn K O h1 k
  have P20 := AreaLower.pw_nn K O P hP0 h1 2
  have P2ne := HeatGood.pw_ne K O h1 P hP0 hPne h10 2
  have hP1 : O.le P K.one := VThetaLo.le_of_sub_nn K O _ _ hd.1
  obtain ⟨hd2, lg2⟩ := sq_long K O h1 P hP0 hd
  have s1 := first_step1 K O hdec harch F h1 h10 (pwR K P 2) P20 P2ne hd2 Xl hXg M hX (lg2 M hM) g hg hg0 hxy
  have hYg := L1Full.Good_prod K O Xl hXg M hX F
  have hYl := HeatSecondStep.len_prodL K Xl M
  have coY := L1Full.co_prodL K Xl M hX
  have hBl := SecondRing.len_heat K (pwR K P 2) (2 * M + 3) 0
  have Bco : ∀ k, k < 2 * M + 3 → co K (HeatDec.heat K (pwR K P 2) 0 (2 * M + 3)) k = HeatLRUpperK.kQ K (pwR K P 2) k :=
    fun k hk => by rw [HeatGood.coY K (pwR K P 2) (2 * M + 3) k hk]; rfl
  have ⟨yb, _, _, _⟩ := hYg
  have fac := HeatSecondStep.lr_factor K O F (L1Full.prodL K Xl M) (HeatDec.heat K (pwR K P 2) 0 (2 * M + 3)) (2 * M + 3) hYl hBl yb
    (HeatGood.co_nn K O h1 (pwR K P 2) P20 (2 * M + 3))
    (fun k hk => by
      rw [HeatGood.coY K (pwR K P 2) (2 * M + 3) k hk]; unfold HalfRatio.Yh; intro e
      exact HeatGood.pw_ne K O h1 (pwR K P 2) P20 P2ne h10 _ (O.pos_mul_eq_zero _ _ (nn _) (GridQ.cN_pos K O h1 h10 k) e))
    (fun m hm => by
      have t := s1 m
      unfold DecLR.LRat at t ⊢
      rw [coY (m + 1), coY m, Bco m (Nat.lt_of_succ_lt hm), Bco (m + 1) hm]
      exact t)
  obtain ⟨fx, fn, fd⟩ := fac
  exact first_step1 K O hdec harch F h1 h10 P hP0 hPne hd (L1Full.prodL K Xl M) hYg (2 * M + 1) hYl (long_mono K O h1 P hd M _ (len2 M) hM) _ fd fn fx n

theorem mk_class1 (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero)
    (harch : ∀ δ C : R, O.le K.zero δ → δ ≠ K.zero → ∃ n : Nat, ¬ O.le (K.mul (cN K n) δ) C) (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (P : R) (hP0 : O.le K.zero P)
    (hPne : P ≠ K.zero) (hd : YMChain.Pos K O (K.add K.one (K.neg P)))
    (Xl : List R) (hXg : L1Full.Good K O Xl) (M : Nat) (hX : Xl.length = M + 2) (hM : Long K O P M)
    (g : Nat → R) (hg : ∀ m, O.le (g (m + 1)) (g m)) (hg0 : ∀ m, O.le K.zero (g m))
    (hxy : ∀ k, co K Xl k = K.mul (co K (HeatDec.heat K (pwR K (pwR K P 2) 2) 0 (M + 2)) k) (g k)) (n : Nat) :
    O.le (K.mul (co K (decM K O F 0 (L1Full.prodL K (L1Full.prodL K Xl M) (2 * M + 1))) (n + 1))
        (co K (HeatDec.heat K (pwR K (pwR K P 2) 2) 0 (4 * M + 5)) n))
      (K.mul (co K (decM K O F 0 (L1Full.prodL K (L1Full.prodL K Xl M) (2 * M + 1))) n)
        (co K (HeatDec.heat K (pwR K (pwR K P 2) 2) 0 (4 * M + 5)) (n + 1))) := by
  have hYl := HeatSecondStep.len_prodL K (L1Full.prodL K Xl M) (2 * M + 1)
  have hY1 := HeatSecondStep.len_prodL K Xl M
  have coA := L1Full.co_prodL K (L1Full.prodL K Xl M) (2 * M + 1) hY1
  have hYg := L1Full.Good_prod K O Xl hXg M hX F
  have ⟨yb, _, _, _⟩ := hYg
  have Ann : ∀ t, O.le K.zero (co K (L1Full.prodL K (L1Full.prodL K Xl M) (2 * M + 1)) t) := fun t => by
    rw [coA t]; exact HeatL1All.cgc_nn K O _ _ (2 * M + 2) hY1 yb yb t
  have tp := two_products1 K O hdec harch F h1 h10 P hP0 hPne hd Xl hXg M hX hM g hg hg0 hxy
  have L5 : 2 * (2 * M + 1) + 3 = 4 * M + 5 := by lib_nat
  have h : ∀ m, O.le (K.mul (co K (L1Full.prodL K (L1Full.prodL K Xl M) (2 * M + 1)) (m + 1)) (co K (HeatDec.heat K P 0 (4 * M + 5)) m))
      (K.mul (co K (L1Full.prodL K (L1Full.prodL K Xl M) (2 * M + 1)) m) (co K (HeatDec.heat K P 0 (4 * M + 5)) (m + 1))) := by
    intro m
    cases Nat.lt_or_ge (m + 1) (4 * M + 5) with
    | inl hm =>
      have t := tp m
      unfold DecLR.LRat at t
      rw [coA (m + 1), coA m, HeatGood.coY K P (4 * M + 5) m (Nat.lt_of_succ_lt hm), HeatGood.coY K P (4 * M + 5) (m + 1) hm]
      exact t
    | inr hm =>
      rw [HeatLR.co_out K _ (m + 1) (by rw [hYl, L5]; exact hm),
        show K.mul K.zero (co K (HeatDec.heat K P 0 (4 * M + 5)) m) = K.zero by lib_ring]
      exact O.mul_nonneg _ _ (Ann m) (HeatGood.co_nn K O h1 P hP0 (4 * M + 5) (m + 1))
  have d := DecLR.dec_LR_heat K O F h1 h10 P hP0 _ (4 * M + 5) Ann (HeatMKClass.w_nn K O F h1 h10) h n
  rw [Migdal.pw_pw K P 2 2] at ⊢
  exact d

theorem itM_ge (M : Nat) : ∀ k, M ≤ FlowIter.itM M k
  | 0 => Nat.le_refl M
  | k + 1 => by
    have a : ∀ x : Nat, x ≤ 4 * x + 3 := fun x => Nat.le_trans (Nat.le_add_right x (3 * x + 3)) (Nat.le_of_eq (by lib_nat))
    show M ≤ 4 * FlowIter.itM M k + 3
    exact Nat.le_trans (itM_ge M k) (a _)

theorem flow_iter1 (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero)
    (harch : ∀ δ C : R, O.le K.zero δ → δ ≠ K.zero → ∃ n : Nat, ¬ O.le (K.mul (cN K n) δ) C) (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (P : R) (hP0 : O.le K.zero P)
    (hPne : P ≠ K.zero) (hd : YMChain.Pos K O (K.add K.one (K.neg P))) (X : List R) (M : Nat) (hM : Long K O P M)
    (h0 : FlowIter.Cls K O (pwR K (pwR K P 2) 2) X M) :
    ∀ k, FlowIter.Cls K O (pwR K (pwR K P 2) 2) (FlowIter.itX K O F X M k) (FlowIter.itM M k)
  | 0 => h0
  | k + 1 => by
    have ⟨hg, ha, hl, g, gdec, gnn, gxy⟩ := flow_iter1 hdec harch F h1 h10 P hP0 hPne hd X M hM h0 k
    have fs := FlowStep.flow_step K O F h1 h10 _ hg _ hl ha
    have hq0 : O.le K.zero (pwR K (pwR K P 2) 2) := AreaLower.pw_nn K O _ (AreaLower.pw_nn K O P hP0 h1 2) h1 2
    have hqne : pwR K (pwR K P 2) 2 ≠ K.zero :=
      HeatGood.pw_ne K O h1 _ (AreaLower.pw_nn K O P hP0 h1 2) (HeatGood.pw_ne K O h1 P hP0 hPne h10 2) h10 2
    have hlen : (FlowIter.itX K O F X M (k + 1)).length = 4 * FlowIter.itM M k + 5 := FlowStep.len_mk K O F _ _
    have lr := fun n => mk_class1 K O hdec harch F h1 h10 P hP0 hPne hd _ hg _ hl (long_mono K O h1 P hd M _ (itM_ge M k) hM) g gdec gnn gxy n
    obtain ⟨g', gd', gn', gx'⟩ := FlowIter.ratio_form K O F h1 h10 _ hq0 hqne (FlowIter.itX K O F X M (k + 1)) (4 * FlowIter.itM M k + 5) hlen
      fs.1.1 lr
    exact ⟨fs.1, fs.2, hlen, g', gd', gn', gx'⟩

/-- **the MK flow from the heat-kernel weight stays in the class at every step, 0 < P < 1** -/
theorem flow_heat1 (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero)
    (harch : ∀ δ C : R, O.le K.zero δ → δ ≠ K.zero → ∃ n : Nat, ¬ O.le (K.mul (cN K n) δ) C) (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (P : R) (hP0 : O.le K.zero P)
    (hPne : P ≠ K.zero) (hd : YMChain.Pos K O (K.add K.one (K.neg P))) (M k : Nat) (hM : Long K O P M) :
    FlowIter.Cls K O (pwR K (pwR K P 2) 2)
      (FlowIter.itX K O F (HeatDec.heat K (pwR K (pwR K P 2) 2) 0 (M + 2)) M k) (FlowIter.itM M k) := by
  have hP1 : O.le P K.one := VThetaLo.le_of_sub_nn K O _ _ hd.1
  have P20 := AreaLower.pw_nn K O P hP0 h1 2
  have q0 : O.le K.zero (pwR K (pwR K P 2) 2) := AreaLower.pw_nn K O _ P20 h1 2
  have hq1 : O.le (pwR K (pwR K P 2) 2) K.one := Tail.pw_le_one K O h1 _ P20 (Tail.pw_le_one K O h1 P hP0 hP1 2) 2
  have qne : pwR K (pwR K P 2) 2 ≠ K.zero :=
    HeatGood.pw_ne K O h1 _ P20 (HeatGood.pw_ne K O h1 P hP0 hPne h10 2) h10 2
  have hG := heat_good1 K O h1 h10 P hP0 hd (pwR K (pwR K P 2) 2) q0 qne 4
    (by rw [Migdal.pw_pw K (pwR K P 2) 2 2, Migdal.pw_pw K P 2 (2 * 2)]) M hM
  have h0 : FlowIter.Cls K O (pwR K (pwR K P 2) 2) (HeatDec.heat K (pwR K (pwR K P 2) 2) 0 (M + 2)) M :=
    ⟨hG, FlowHeat.heat_anoninc K O h1 _ q0 hq1 (M + 2),
      SecondRing.len_heat K _ (M + 2) 0, fun _ => K.one, fun _ => O.le_refl _, fun _ => h1, fun j => by
        show co K (HeatDec.heat K (pwR K (pwR K P 2) 2) 0 (M + 2)) j = K.mul (co K (HeatDec.heat K (pwR K (pwR K P 2) 2) 0 (M + 2)) j) K.one
        lib_ring⟩
  exact flow_iter1 K O hdec harch F h1 h10 P hP0 hPne hd _ M hM h0 k

end FlowAll

#print axioms FlowAll.pw_anti
#print axioms FlowAll.long_mono
#print axioms FlowAll.long_ex
#print axioms FlowAll.edge
#print axioms FlowAll.heat_good1
#print axioms FlowAll.sq_long
#print axioms FlowAll.first_step1
#print axioms FlowAll.len2
#print axioms FlowAll.two_products1
#print axioms FlowAll.mk_class1
#print axioms FlowAll.itM_ge
#print axioms FlowAll.flow_iter1
#print axioms FlowAll.flow_heat1