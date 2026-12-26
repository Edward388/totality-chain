/-
  ym/MKHalf — T45, MK-dec: the one-step gain reduced to a statement about ONE bond-moving product.
  f4 x = x⁴, T b L p N the two-slope list of ym/MKDecFlow (u-ratios p^(2k+3) up to L, then ratio-of-ratios b).
    HalfGain   for every P ≤ P0 and every long enough N:  T(P²; P0⁴)·T(P²; P0⁴)  ≼_LR  T(η P; P0²)
    prod_cmp   the product keeps ≼_LR (v-good lists of equal length)
    dec_two    decimation maps T b L p N exactly to T b⁴ L p⁴ N
    dec_below  W ≼_LR T b L p N gives decM W ≼_LR T b⁴ L p⁴ N
    two_half   HalfGain at P0² (factor ζ²) and at P0 (factor η) give one full step  T(P⁴) ↦ ≼_LR T((ηζP)⁴)
    enter_half both, with ηζ < 1 ⇒ every flow below T(P0⁴) has x_1 ≤ 2 ε x_0 after finitely many steps, for every ε > 0
  Status: HalfGain is a hypothesis (open); double-precision runs support it (work/cert/A/mkdec/halfgain.py).
  Lean 4 core only, no axioms.
-/
import ym.MKDecFlow

namespace MKHalf

open YMChain LinkIntegral SU2Char UVRec HeatPair MKDecFlow

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def f4 (x : R) : R := K.mul (K.mul x x) (K.mul x x)

/-- **the gain of one product** (hypothesis of this file) -/
def HalfGain (F : OField.OF K O) (P0 : R) (L : Nat) (η : R) : Prop :=
  ∀ (P : R) (N : Nat), O.le K.zero P → P ≠ K.zero → O.le P P0 → L ≤ N → FlowAll.Long K O (K.mul P0 P0) (N + 1) →
    FlowCmp.Below K O (L1Full.prodL K (T K (f4 K P0) L (K.mul P P) N) (N + 1)) (T K (K.mul P0 P0) L (K.mul η P) (2 * N + 2))

/-- **one product keeps the comparison** -/
theorem prod_cmp (F : OField.OF K O) (X Y : List R) (hX : L1Full.Good K O X) (hY : L1Full.Good K O Y) (M : Nat)
    (lX : X.length = M + 2) (lY : Y.length = M + 2) (h : FlowCmp.Below K O X Y) :
    FlowCmp.Below K O (L1Full.prodL K X M) (L1Full.prodL K Y M) := by
  obtain ⟨g, gd, gn, gx⟩ := h
  refine FlowCmp.ratio_formB K O F _ _ (2 * M + 3) (HeatSecondStep.len_prodL K X M) (HeatSecondStep.len_prodL K Y M)
    (L1Full.Good_prod K O Y hY M lY F) (L1Full.Good_prod K O X hX M lX F).1 ?_
  intro n
  rw [L1Full.co_prodL K X M lX, L1Full.co_prodL K X M lX, L1Full.co_prodL K Y M lY, L1Full.co_prodL K Y M lY]
  exact HeatL1All.l1_all K O F X Y hX hY M lX lY g gd gn gx n

theorem step_four (a b : R) : ∀ L k, MonoRef.step (f4 K a) (f4 K b) L k = f4 K (MonoRef.step a b L k)
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | L + 1, k + 1 => step_four a b L k

theorem f4_mul (a b : R) : f4 K (K.mul a b) = K.mul (f4 K a) (f4 K b) := by
  unfold f4
  lib_ring

theorem rs_four (r0 : R) (ρ ρ' : Nat → R) (h : ∀ k, ρ' k = f4 K (ρ k)) : ∀ k, MonoRef.rs K (f4 K r0) ρ' k = f4 K (MonoRef.rs K r0 ρ k)
  | 0 => rfl
  | k + 1 => by
    show K.mul (ρ' k) (MonoRef.rs K (f4 K r0) ρ' k) = f4 K (K.mul (ρ k) (MonoRef.rs K r0 ρ k))
    rw [h k, rs_four r0 ρ ρ' h k, f4_mul]

theorem us_four (r r' : Nat → R) (h : ∀ k, r' k = f4 K (r k)) : ∀ k, MonoRef.us K r' k = f4 K (MonoRef.us K r k)
  | 0 => by
    show K.one = K.mul (K.mul K.one K.one) (K.mul K.one K.one)
    lib_ring
  | k + 1 => by
    show K.mul (r' k) (MonoRef.us K r' k) = f4 K (K.mul (r k) (MonoRef.us K r k))
    rw [h k, us_four r r' h k, f4_mul]

theorem co_T (b : R) (L : Nat) (p : R) (N k : Nat) : co K (T K b L p N) k = K.mul (cN K (k + 1))
    (MonoRef.cut K (N + 3) (MonoRef.us K (MonoRef.rs K (K.mul (K.mul p p) p) (MonoRef.step (K.mul p p) b L))) k) :=
  MonoRef.co_refL K _ _ N k

/-- the coefficients of T b⁴ L p⁴ N -/
theorem co_T4 (b : R) (L : Nat) (p : R) (N k : Nat) : co K (T K (f4 K b) L (f4 K p) N) k = K.mul (cN K (k + 1))
    (f4 K (MonoRef.cut K (N + 3) (MonoRef.us K (MonoRef.rs K (K.mul (K.mul p p) p) (MonoRef.step (K.mul p p) b L))) k)) := by
  have e0 : K.mul (K.mul (f4 K p) (f4 K p)) (f4 K p) = f4 K (K.mul (K.mul p p) p) := by
    unfold f4
    lib_ring
  have e1 : K.mul (f4 K p) (f4 K p) = f4 K (K.mul p p) := by
    unfold f4
    lib_ring
  rw [co_T, e0, e1]
  have h := us_four K _ _ (rs_four K (K.mul (K.mul p p) p) _ _ (step_four K (K.mul p p) b L)) k
  cases Nat.lt_or_ge k (N + 3) with
  | inl hk => rw [MonoRef.cut_lt K _ _ _ hk, MonoRef.cut_lt K _ _ _ hk, h]
  | inr hk =>
    rw [MonoRef.cut_ge K _ _ _ hk, MonoRef.cut_ge K _ _ _ hk]
    unfold f4
    lib_ring

/-- **decimation is exact on the two-slope lists** -/
theorem dec_two (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (b : R) (L : Nat) (p : R) (N k : Nat) :
    co K (MigdalCone.decM K O F 0 (T K b L p N)) k = co K (T K (f4 K b) L (f4 K p) N) k := by
  rw [DimRow.decM_Yd K O F h1 h10, co_T4, co_T]
  have e := F.mul_inv _ (MonoRef.cN_ne K O h1 h10 k)
  generalize MonoRef.cut K (N + 3) (MonoRef.us K (MonoRef.rs K (K.mul (K.mul p p) p) (MonoRef.step (K.mul p p) b L))) k = v
  generalize F.inv (cN K (k + 1)) = i at e ⊢
  generalize cN K (k + 1) = c at e ⊢
  have e2 : K.mul (K.mul c v) i = v := by
    rw [show K.mul (K.mul c v) i = K.mul (K.mul c i) v by lib_ring, e]
    lib_ring
  rw [e2]
  rfl

theorem f4_nn (h : R) (hh : O.le K.zero h) : O.le K.zero (f4 K h) :=
  O.mul_nonneg _ _ (O.mul_nonneg _ _ hh hh) (O.mul_nonneg _ _ hh hh)

theorem f4_mono (a b : R) (ha : O.le K.zero a) (hab : O.le a b) : O.le (f4 K a) (f4 K b) := by
  have hb := O.le_trans _ _ _ ha hab
  have s := mul_mono K O a b a b ha hb hab hab
  exact mul_mono K O _ _ _ _ (O.mul_nonneg _ _ ha ha) (O.mul_nonneg _ _ hb hb) s s

/-- **decimation of a list below T b L p N** -/
theorem dec_below (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (b : R) (L : Nat) (p : R) (N : Nat) (X : List R)
    (h : FlowCmp.Below K O X (T K b L p N)) :
    FlowCmp.Below K O (MigdalCone.decM K O F 0 X) (T K (f4 K b) L (f4 K p) N) := by
  obtain ⟨g, gd, gn, gx⟩ := h
  refine ⟨fun m => f4 K (g m), fun m => f4_mono K O _ _ (gn _) (gd m), fun m => f4_nn K O _ (gn m), fun k => ?_⟩
  show _ = K.mul (co K (T K (f4 K b) L (f4 K p) N) k) (f4 K (g k))
  rw [← dec_two K O F h1 h10 b L p N k, DimRow.decM_Yd K O F h1 h10, DimRow.decM_Yd K O F h1 h10, gx k]
  unfold f4
  lib_ring

theorem long_sq (h1 : O.le K.zero K.one) (b : R) (hb : O.le K.zero b) (hd : YMChain.Pos K O (K.add K.one (K.neg b))) :
    YMChain.Pos K O (K.add K.one (K.neg (K.mul b b))) ∧ ∀ M, FlowAll.Long K O b M → FlowAll.Long K O (K.mul b b) M := by
  have s := FlowAll.sq_long K O h1 b hb hd
  have e : pwR K b 2 = K.mul b b := by
    show K.mul (K.mul K.one b) b = _
    lib_ring
  rw [e] at s
  exact s

/-- **two products with a gain, then decimation: one full step** -/
theorem two_half (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (P0 ζ η : R) (L : Nat)
    (hP0 : O.le K.zero P0) (hP1 : O.le P0 K.one) (hd : YMChain.Pos K O (K.add K.one (K.neg (K.mul P0 P0))))
    (hζ : O.le K.zero ζ) (hζn : ζ ≠ K.zero) (hζ1 : O.le ζ K.one)
    (H1 : HalfGain K O F (K.mul P0 P0) L (K.mul ζ ζ)) (H2 : HalfGain K O F P0 L η) (P : R) (N : Nat) (hP : O.le K.zero P)
    (hPn : P ≠ K.zero) (hPP : O.le P P0) (hLN : L ≤ N) (hl : FlowAll.Long K O (K.mul P0 P0) (N + 1)) :
    FlowCmp.Below K O (FlowStep.mk K O F (T K (K.mul (f4 K P0) (f4 K P0)) L (f4 K P) N) (N + 1))
      (T K (K.mul (f4 K P0) (f4 K P0)) L (f4 K (K.mul η (K.mul ζ P))) (4 * N + 6)) := by
  have b0 := O.mul_nonneg _ _ hP0 hP0
  have b1 := mul_le_one K O h1 _ _ hP0 hP1 hP1
  have s1 := long_sq K O h1 _ b0 hd
  have s2 := long_sq K O h1 _ (O.mul_nonneg _ _ b0 b0) s1.1
  have sP := mul_mono K O P P0 P P0 hP hP0 hPP hPP
  have PP := O.mul_nonneg _ _ hP hP
  have PPn := FlowStep.mul_ne K O F h10 _ _ hPn hPn
  have z0 := O.mul_nonneg _ _ hζ hP
  have zn := FlowStep.mul_ne K O F h10 _ _ hζn hPn
  have zP : O.le (K.mul ζ P) P0 := O.le_trans _ _ _ (mul_mono K O ζ K.one P P hζ hP hζ1 (O.le_refl _))
    (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) hPP)
  have zz := mul_mono K O _ P0 _ P0 z0 hP0 zP zP
  have up : N + 1 ≤ 2 * N + 2 + 1 := Nat.succ_le_succ (Nat.le_trans (Nat.le_add_right N (N + 2)) (Nat.le_of_eq (by lib_nat)))
  have up' : N ≤ 2 * N + 2 := Nat.le_of_succ_le_succ up
  -- first product
  have c1 := H1 (K.mul P P) N PP PPn sP hLN (s1.2 _ hl)
  rw [show K.mul (K.mul ζ ζ) (K.mul P P) = K.mul (K.mul ζ P) (K.mul ζ P) by lib_ring] at c1
  have hl2 := FlowAll.long_mono K O h1 _ hd _ _ up hl
  -- second product
  have c2 := H2 (K.mul ζ P) (2 * N + 2) z0 zn zP (Nat.le_trans hLN up') hl2
  have ⟨gX, _⟩ := t_good K O F h1 h10 (f4 K P0) (f4 K P) L N (f4_nn K O _ hP)
    (FlowStep.mul_ne K O F h10 _ _ PPn PPn) (f4_mono K O _ _ hP hPP) (mul_le_one K O h1 _ _ b0 b1 b1) hLN (s2.2 _ (s1.2 _ hl))
  have ⟨gY, _⟩ := t_good K O F h1 h10 (K.mul P0 P0) (K.mul (K.mul ζ P) (K.mul ζ P)) L (2 * N + 2) (O.mul_nonneg _ _ z0 z0)
    (FlowStep.mul_ne K O F h10 _ _ zn zn) zz b1 (Nat.le_trans hLN up') (s1.2 _ hl2)
  have gZ := L1Full.Good_prod K O _ gX (N + 1) (len_T K _ _ _ _) F
  have lZ : (L1Full.prodL K (T K (K.mul (f4 K P0) (f4 K P0)) L (f4 K P) N) (N + 1)).length = 2 * N + 2 + 1 + 2 :=
    HeatSecondStep.len_prodL K _ _
  have c3 := below_trans K O _ _ _ (prod_cmp K O F _ _ gZ gY (2 * N + 2 + 1) lZ (len_T K _ _ _ _) c1) c2
  have c4 := dec_below K O F h1 h10 _ L _ _ _ c3
  have eb : f4 K (K.mul P0 P0) = K.mul (f4 K P0) (f4 K P0) := f4_mul K P0 P0
  have en : 2 * (2 * N + 2) + 2 = 4 * N + 6 := by lib_nat
  rw [eb, en] at c4
  exact c4

/-- **finitely many steps to strong coupling from the one-product gain** -/
theorem flow_half (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (P0 ζ η : R) (L N0 : Nat)
    (hP0 : O.le K.zero P0) (hPn : P0 ≠ K.zero) (hP1 : O.le P0 K.one) (hd : YMChain.Pos K O (K.add K.one (K.neg (K.mul P0 P0))))
    (hζ : O.le K.zero ζ) (hζn : ζ ≠ K.zero) (hζ1 : O.le ζ K.one) (hη : O.le K.zero η) (hηn : η ≠ K.zero) (hη1 : O.le η K.one)
    (H1 : HalfGain K O F (K.mul P0 P0) L (K.mul ζ ζ)) (H2 : HalfGain K O F P0 L η)
    (hLN : L ≤ N0) (hl : FlowAll.Long K O (K.mul P0 P0) (N0 + 1)) (X : List R) (hXg : L1Full.Good K O X)
    (hXa : FlowStep.ANoninc K O X) (hXl : X.length = N0 + 1 + 2)
    (hb : FlowCmp.Below K O X (T K (K.mul (f4 K P0) (f4 K P0)) L (f4 K P0) N0)) :
    ∀ k, L1Full.Good K O (FlowIter.itX K O F X (N0 + 1) k) ∧ FlowStep.ANoninc K O (FlowIter.itX K O F X (N0 + 1) k) ∧
      (FlowIter.itX K O F X (N0 + 1) k).length = lev N0 k + 1 + 2 ∧
      FlowCmp.Below K O (FlowIter.itX K O F X (N0 + 1) k)
        (T K (K.mul (f4 K P0) (f4 K P0)) L (f4 K (K.mul (pwR K (K.mul η ζ) k) P0)) (lev N0 k))
  | 0 => by
    refine ⟨hXg, hXa, hXl, ?_⟩
    have e : K.mul (pwR K (K.mul η ζ) 0) P0 = P0 := by
      show K.mul K.one P0 = P0
      lib_ring
    rw [e]
    exact hb
  | k + 1 => by
    have ⟨xg, xa, xl, xb⟩ := flow_half F h1 h10 P0 ζ η L N0 hP0 hPn hP1 hd hζ hζn hζ1 hη hηn hη1 H1 H2 hLN hl X hXg hXa hXl hb k
    have ⟨q0, qn, q1⟩ := pk_facts K O F h1 h10 P0 (K.mul η ζ) hP0 hPn (O.mul_nonneg _ _ hη hζ)
      (FlowStep.mul_ne K O F h10 _ _ hηn hζn) (mul_le_one K O h1 _ _ hη hη1 hζ1) k
    have hLk := Nat.le_trans hLN (lev_ge N0 k)
    have lk := FlowAll.long_mono K O h1 _ hd _ _ (Nat.succ_le_succ (lev_ge N0 k)) hl
    have b0 := O.mul_nonneg _ _ hP0 hP0
    have b1 := mul_le_one K O h1 _ _ hP0 hP1 hP1
    have s1 := long_sq K O h1 _ b0 hd
    have s2 := long_sq K O h1 _ (O.mul_nonneg _ _ b0 b0) s1.1
    have qq := FlowStep.mul_ne K O F h10 _ _ qn qn
    have ⟨tg, ta⟩ := t_good K O F h1 h10 (f4 K P0) _ L (lev N0 k) (f4_nn K O _ q0) (FlowStep.mul_ne K O F h10 _ _ qq qq)
      (f4_mono K O _ _ q0 q1) (mul_le_one K O h1 _ _ b0 b1 b1) hLk (s2.2 _ (s1.2 _ lk))
    have fx := FlowStep.flow_step K O F h1 h10 _ xg _ xl xa
    have c := FlowCmp.mk_cmp K O F h1 h10 _ _ xg tg _ xl (len_T K _ _ _ _) ta xb
    have g := two_half K O F h1 h10 P0 ζ η L hP0 hP1 hd hζ hζn hζ1 H1 H2 _ (lev N0 k) q0 qn q1 hLk lk
    have e : K.mul (pwR K (K.mul η ζ) (k + 1)) P0 = K.mul η (K.mul ζ (K.mul (pwR K (K.mul η ζ) k) P0)) := by
      show K.mul (K.mul (pwR K (K.mul η ζ) k) (K.mul η ζ)) P0 = _
      lib_ring
    show L1Full.Good K O (FlowStep.mk K O F (FlowIter.itX K O F X (N0 + 1) k) (FlowIter.itM (N0 + 1) k)) ∧
      FlowStep.ANoninc K O (FlowStep.mk K O F (FlowIter.itX K O F X (N0 + 1) k) (FlowIter.itM (N0 + 1) k)) ∧
      (FlowStep.mk K O F (FlowIter.itX K O F X (N0 + 1) k) (FlowIter.itM (N0 + 1) k)).length = 4 * lev N0 k + 6 + 1 + 2 ∧
      FlowCmp.Below K O (FlowStep.mk K O F (FlowIter.itX K O F X (N0 + 1) k) (FlowIter.itM (N0 + 1) k))
        (T K (K.mul (f4 K P0) (f4 K P0)) L (f4 K (K.mul (pwR K (K.mul η ζ) (k + 1)) P0)) (4 * lev N0 k + 6))
    rw [itM_lev, e]
    exact ⟨fx.1, fx.2, FlowStep.len_mk K O F _ _, below_trans K O _ _ _ c g⟩

/-- **strong coupling after finitely many steps from the one-product gain** -/
theorem enter_half (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (harch : ∀ δ C : R, O.le K.zero δ → δ ≠ K.zero → ∃ n : Nat, ¬ O.le (K.mul (cN K n) δ) C) (P0 ζ η : R) (L N0 : Nat)
    (hP0 : O.le K.zero P0) (hPn : P0 ≠ K.zero) (hP1 : O.le P0 K.one) (hd : YMChain.Pos K O (K.add K.one (K.neg (K.mul P0 P0))))
    (hζ : O.le K.zero ζ) (hζn : ζ ≠ K.zero) (hζ1 : O.le ζ K.one) (hη : O.le K.zero η) (hηn : η ≠ K.zero) (hη1 : O.le η K.one)
    (hθ : YMChain.Pos K O (K.add K.one (K.neg (K.mul η ζ))))
    (H1 : HalfGain K O F (K.mul P0 P0) L (K.mul ζ ζ)) (H2 : HalfGain K O F P0 L η)
    (hLN : L ≤ N0) (hl : FlowAll.Long K O (K.mul P0 P0) (N0 + 1)) (X : List R) (hXg : L1Full.Good K O X)
    (hXa : FlowStep.ANoninc K O X) (hXl : X.length = N0 + 1 + 2)
    (hb : FlowCmp.Below K O X (T K (K.mul (f4 K P0) (f4 K P0)) L (f4 K P0) N0)) (ε : R) (hε : YMChain.Pos K O ε) :
    ∃ k, O.le (co K (FlowIter.itX K O F X (N0 + 1) k) 1)
      (K.mul (K.add K.one K.one) (K.mul ε (co K (FlowIter.itX K O F X (N0 + 1) k) 0))) := by
  have t0 := O.mul_nonneg _ _ hη hζ
  obtain ⟨k, hk⟩ := pw_small K O h1 harch (K.mul η ζ) ε t0 hθ hε
  refine ⟨k, ?_⟩
  have ⟨xg, _, _, xb⟩ := flow_half K O F h1 h10 P0 ζ η L N0 hP0 hPn hP1 hd hζ hζn hζ1 hη hηn hη1 H1 H2 hLN hl X hXg hXa hXl hb k
  have ⟨q0, _, q1⟩ := pk_facts K O F h1 h10 P0 (K.mul η ζ) hP0 hPn t0 (FlowStep.mul_ne K O F h10 _ _ hηn hζn)
    (mul_le_one K O h1 _ _ hη hη1 hζ1) k
  have r := first_ratio K O h1 _ L _ _ (f4_nn K O _ q0) _ xb
  have w := AreaLower.pw_nn K O (K.mul η ζ) t0 h1 k
  have qk : O.le (K.mul (pwR K (K.mul η ζ) k) P0) ε :=
    O.le_trans _ _ _ (mul_mono K O _ _ _ _ w h1 (O.le_refl _) hP1) (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) hk)
  have ql := O.le_trans _ _ _ q1 hP1
  generalize K.mul (pwR K (K.mul η ζ) k) P0 = q at q0 ql qk r
  -- x·q ≤ q for 0 ≤ x ≤ 1
  have sh : ∀ x y : R, O.le K.zero x → O.le x K.one → O.le y q → O.le K.zero y → O.le (K.mul x y) q := fun x y x0 x1 yq y0 =>
    O.le_trans _ _ _ (mul_mono K O x K.one y y x0 y0 x1 (O.le_refl _)) (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) yq)
  have qq0 := O.mul_nonneg _ _ q0 q0
  have qq1 := mul_le_one K O h1 _ _ q0 ql ql
  have a0 := f4_nn K O _ q0
  have a1 := mul_le_one K O h1 _ _ qq0 qq1 qq1
  have aq : O.le (f4 K q) q := sh _ _ qq0 qq1 (sh _ _ q0 ql (O.le_refl _) q0) qq0
  have cube := O.le_trans _ _ _ (sh (K.mul (f4 K q) (f4 K q)) (f4 K q) (O.mul_nonneg _ _ a0 a0) (mul_le_one K O h1 _ _ a0 a1 a1) aq a0) qk
  refine O.le_trans _ _ _ r ?_
  exact of_cert K O _ _ _ (O.mul_nonneg _ _ (TMZ.nn_add K O _ _ h1 h1) (O.mul_nonneg _ _ (to_sub K O _ _ cube) (xg.1 0))) (by lib_ring)

end MKHalf

#print axioms MKHalf.prod_cmp
#print axioms MKHalf.step_four
#print axioms MKHalf.f4_mul
#print axioms MKHalf.rs_four
#print axioms MKHalf.us_four
#print axioms MKHalf.co_T
#print axioms MKHalf.co_T4
#print axioms MKHalf.dec_two
#print axioms MKHalf.f4_nn
#print axioms MKHalf.f4_mono
#print axioms MKHalf.dec_below
#print axioms MKHalf.long_sq
#print axioms MKHalf.two_half
#print axioms MKHalf.flow_half
#print axioms MKHalf.enter_half
