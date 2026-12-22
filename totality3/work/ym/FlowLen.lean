/-
  ym/FlowLen — T45, MK-dec (D3''): comparison of two Migdal–Kadanoff flows started from lists of DIFFERENT lengths.
  ym/FlowCmp compares flows whose starts have the same truncation length.  Here the smaller list may be shorter:
    one_step_len   one bond-moving factor for a fixed v-good factor B and any number of rows
                   (rows more than |B| above the level are zero, so ym/L1Full.one_step_gen applies)
    fac_len        X·B ≼_LR Y·B for X = Y·g, g >= 0 nonincreasing, any lengths
    l1_len         **X·X ≼_LR Y·Y at every level when |X| <= |Y|**
    ratio_len      the ratio form against a v-good reference that is at least as long
    mk_cmp_len     one MK step keeps X ≼_LR Y
    cmp_iter_len   **X_k ≼_LR Y_k at every step k of the two flows**
    trunc_below, trunc_flow   a truncation of a list is below the list; so along the whole flow the truncated start stays
                   below the longer one (monotone in the truncation length)
  Lean 4 core only, no axioms.
-/
import ym.FlowCmp

namespace FlowLen

open YMChain SU2Haar SU2Char Fusion MigdalCone CgSplit HeatPair QBinom LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- zero terms at the end of a sum can be dropped -/
theorem sum_cut (f : Nat → R) (N : Nat) (h : ∀ k, N ≤ k → f k = K.zero) : ∀ d, sumN K f (N + d) = sumN K f N
  | 0 => rfl
  | d + 1 => by
    show K.add (sumN K f (N + d)) (f (N + d)) = sumN K f N
    rw [sum_cut f N h d, h (N + d) (Nat.le_add_right _ _)]
    lib_ring

/-- **one bond-moving factor for any number of rows** -/
theorem one_step_len (F : OField.OF K O) (B : List R) (hBg : L1Full.Good K O B) (M n : Nat)
    (y g : Nat → R) (hy : ∀ k, O.le K.zero (y k)) (hg : ∀ m, O.le (g (m + 1)) (g m)) (hg0 : ∀ m, O.le K.zero (g m)) :
    O.le (K.mul (sumN K (fun k => K.mul (K.mul (y k) (CgWindow.Psi K B k (n + 1))) (g k)) (M + 1))
        (sumN K (fun k => K.mul (y k) (CgWindow.Psi K B k n)) (M + 1)))
      (K.mul (sumN K (fun k => K.mul (K.mul (y k) (CgWindow.Psi K B k n)) (g k)) (M + 1))
        (sumN K (fun k => K.mul (y k) (CgWindow.Psi K B k (n + 1))) (M + 1))) := by
  cases Nat.lt_or_ge (n + B.length) M with
  | inr h => exact L1Full.one_step_gen K O F B hBg M n h y g hy hg hg0
  | inl h =>
    obtain ⟨d, hd⟩ := L1Zero.ex_add (n + B.length) M (Nat.le_of_lt h)
    have eM : M + 1 = n + B.length + 1 + d := by rw [hd]; lib_nat
    have z0 : ∀ k, n + B.length + 1 ≤ k → CgWindow.Psi K B k n = K.zero := fun k hk => by
      obtain ⟨e, he⟩ := L1Zero.ex_add _ k hk
      rw [he, show n + B.length + 1 + e = n + (B.length + (1 + e)) by lib_nat, CgWindow.Psi_hi]
      exact L1Full.P_zero_far K B _ (Nat.le_add_right _ _) _
    have z1 : ∀ k, n + B.length + 1 ≤ k → CgWindow.Psi K B k (n + 1) = K.zero := fun k hk => by
      obtain ⟨e, he⟩ := L1Zero.ex_add _ k hk
      rw [he, show n + B.length + 1 + e = n + 1 + (B.length + e) by lib_nat, CgWindow.Psi_hi]
      exact L1Full.P_zero_far K B _ (Nat.le_add_right _ _) _
    rw [eM, sum_cut K (fun k => K.mul (K.mul (y k) (CgWindow.Psi K B k (n + 1))) (g k)) _ (fun k hk => by rw [z1 k hk]; lib_ring) d,
      sum_cut K (fun k => K.mul (y k) (CgWindow.Psi K B k n)) _ (fun k hk => by rw [z0 k hk]; lib_ring) d,
      sum_cut K (fun k => K.mul (K.mul (y k) (CgWindow.Psi K B k n)) (g k)) _ (fun k hk => by rw [z0 k hk]; lib_ring) d,
      sum_cut K (fun k => K.mul (y k) (CgWindow.Psi K B k (n + 1))) _ (fun k hk => by rw [z1 k hk]; lib_ring) d]
    exact L1Full.one_step_gen K O F B hBg (n + B.length) n (Nat.le_refl _) y g hy hg hg0

/-- the product as a sum over any range covering the first list -/
theorem cgc_cover (a b : List R) (M t : Nat) (ha : a.length ≤ M + 1) :
    cgc K a b t = sumN K (fun j => K.mul (co K a j) (CgWindow.Psi K b j t)) (M + 1) := by
  obtain ⟨d, hd⟩ := L1Zero.ex_add _ _ ha
  rw [hd, sum_cut K (fun j => K.mul (co K a j) (CgWindow.Psi K b j t)) a.length
    (fun k hk => by rw [HeatLR.co_out K a k hk]; lib_ring) d]
  show dot K 0 a (fun j => CgWindow.Psi K b j t) = _
  rw [TripleA.dot_sumN]
  exact sumN_ext K _ _ (fun j => by rw [Nat.zero_add]) _

/-- **X·B ≼_LR Y·B** for X = Y·g, any lengths -/
theorem fac_len (F : OField.OF K O) (B : List R) (hBg : L1Full.Good K O B) (Xl Yl : List R) (M : Nat)
    (hX : Xl.length ≤ M + 1) (hYl : Yl.length ≤ M + 1) (g : Nat → R) (hg : ∀ m, O.le (g (m + 1)) (g m))
    (hg0 : ∀ m, O.le K.zero (g m)) (hxy : ∀ k, co K Xl k = K.mul (co K Yl k) (g k)) (hy : ∀ k, O.le K.zero (co K Yl k)) (n : Nat) :
    O.le (K.mul (cgc K Xl B (n + 1)) (cgc K Yl B n)) (K.mul (cgc K Xl B n) (cgc K Yl B (n + 1))) := by
  have ex : ∀ t, cgc K Xl B t = sumN K (fun k => K.mul (K.mul (co K Yl k) (CgWindow.Psi K B k t)) (g k)) (M + 1) := fun t => by
    rw [cgc_cover K Xl B M t hX]
    exact sumN_ext K _ _ (fun k => by rw [hxy]; lib_ring) _
  rw [ex, ex, cgc_cover K Yl B M n hYl, cgc_cover K Yl B M (n + 1) hYl]
  exact one_step_len K O F B hBg M n (co K Yl) g hy hg hg0

theorem cgc_nn (a b : List R) (hA : ∀ j, O.le K.zero (co K a j)) (hB : ∀ j, O.le K.zero (co K b j)) (t : Nat) :
    O.le K.zero (cgc K a b t) := by
  rw [cgc_cover K a b a.length t (Nat.le_succ _)]
  exact OneFactor.sum_nn K O _ (fun j => O.mul_nonneg _ _ (hA j) (OneStep.Psi_nn' K O b hB j t)) _

/-- (X·Y)_{j+e} ≥ X_j Y_e -/
theorem cgc_ge_term (a b : List R) (hA : ∀ j, O.le K.zero (co K a j)) (hB : ∀ j, O.le K.zero (co K b j)) (j e : Nat)
    (hj : j < a.length) : O.le (K.mul (co K a j) (co K b e)) (cgc K a b (j + e)) := by
  rw [cgc_cover K a b a.length (j + e) (Nat.le_succ _)]
  have ps := (L1Full.Psi_ge K O b hB j (j + e)).1 (Nat.le_add_right _ _) e rfl
  exact O.le_trans _ _ _ (HeatUpperLR.mul_le_l K O (co K a j) _ _ (hA j) ps)
    (L1Full.term_le_sum K O (fun i => K.mul (co K a i) (CgWindow.Psi K b i (j + e)))
      (fun i => O.mul_nonneg _ _ (hA i) (OneStep.Psi_nn' K O b hB i (j + e))) (a.length + 1) j (Nat.lt_succ_of_lt hj))

/-- **L1 for different lengths**: X·X ≼_LR Y·Y at every level when X = Y·g and |X| ≤ |Y| -/
theorem l1_len (F : OField.OF K O) (Xl Yl : List R) (hXg : L1Full.Good K O Xl) (hYg : L1Full.Good K O Yl) (a b : Nat)
    (hX : Xl.length = a + 2) (hYl : Yl.length = b + 2) (hab : a ≤ b)
    (g : Nat → R) (hg : ∀ m, O.le (g (m + 1)) (g m)) (hg0 : ∀ m, O.le K.zero (g m))
    (hxy : ∀ k, co K Xl k = K.mul (co K Yl k) (g k)) (n : Nat) :
    O.le (K.mul (cgc K Xl Xl (n + 1)) (cgc K Yl Yl n)) (K.mul (cgc K Xl Xl n) (cgc K Yl Yl (n + 1))) := by
  have xb := hXg.1
  have yb := hYg.1
  have nnB := cgc_nn K O Xl Yl xb yb
  have nnX := cgc_nn K O Xl Xl xb xb
  have nnY := cgc_nn K O Yl Yl yb yb
  have hab2 : a + 2 ≤ b + 2 := Nat.add_le_add_right hab 2
  cases Nat.lt_or_ge n (2 * a + 3) with
  | inr h =>
    rw [L1Full.cgc_far K Xl a hX (n + 1) (Nat.le_succ_of_le h),
      show K.mul K.zero (cgc K Yl Yl n) = K.zero by lib_ring]
    exact O.mul_nonneg _ _ (nnX n) (nnY (n + 1))
  | inl h =>
    have split : ∃ j e, n = j + e ∧ j < a + 2 ∧ e < b + 2 := by
      cases Nat.lt_or_ge n (a + 2) with
      | inl h1 => exact ⟨0, n, (Nat.zero_add n).symm, Nat.zero_lt_succ _, Nat.lt_of_lt_of_le h1 hab2⟩
      | inr h1 =>
        obtain ⟨e, he⟩ := L1Zero.ex_add (a + 1) n (Nat.le_of_succ_le h1)
        refine ⟨a + 1, e, he, Nat.lt_succ_self _, Nat.lt_of_lt_of_le ?_ hab2⟩
        have t : a + 1 + e < a + 1 + (a + 2) := by
          rw [← he, show a + 1 + (a + 2) = 2 * a + 3 by lib_nat]; exact h
        exact Nat.lt_of_add_lt_add_left t
    have hBn : cgc K Xl Yl n ≠ K.zero := by
      obtain ⟨j, e, en, hj, he⟩ := split
      rw [en]
      refine L1Full.ne_of_ge K O _ _ (O.mul_nonneg _ _ (xb j) (yb e)) (cgc_ge_term K O Xl Yl xb yb j e (by rw [hX]; exact hj)) ?_
      intro z
      exact hYg.2.1 e (by rw [hYl]; exact he) (O.pos_mul_eq_zero _ _ (xb j) (hXg.2.1 j (by rw [hX]; exact hj)) z)
    have lX : Xl.length ≤ b + 1 + 1 := by rw [hX]; exact hab2
    have lY : Yl.length ≤ b + 1 + 1 := by rw [hYl]; exact Nat.le_refl _
    have s1 := fac_len K O F Xl hXg Xl Yl (b + 1) lX lY g hg hg0 hxy yb n
    have s2 := fac_len K O F Yl hYg Xl Yl (b + 1) lX lY g hg hg0 hxy yb n
    rw [L1Full.cgc_comm K Yl Xl, L1Full.cgc_comm K Yl Xl] at s1
    apply GridQ.cancel K O F (cgc K Xl Yl n) _ _ (nnB n) hBn
    have t1 := O.mul_le_mul_right _ _ _ s1 (nnY n)
    have t2 := O.mul_le_mul_right _ _ _ s2 (nnX n)
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ t1 (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_)
      (O.le_trans _ _ _ t2 (TripleE.le_of_eq' K O _ _ ?_)))) <;> lib_ring

theorem step_le {a b : Nat} (h : a ≤ b) (c : Nat) : 2 * a + c ≤ 2 * b + c := Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) c

section
variable (F : OField.OF K O)
include F

/-- **LR comparison back to the ratio form**, against a v-good reference that is at least as long -/
theorem ratio_len (W B : List R) (hWB : W.length ≤ B.length) (hBg : L1Full.Good K O B) (hW0 : ∀ k, O.le K.zero (co K W k))
    (hlr : ∀ n, O.le (K.mul (co K W (n + 1)) (co K B n)) (K.mul (co K W n) (co K B (n + 1)))) :
    FlowCmp.Below K O W B := by
  have Bnn := hBg.1
  have Bne := hBg.2.1
  have Wout : ∀ k, B.length ≤ k → co K W k = K.zero := fun k hk => HeatLR.co_out K W k (Nat.le_trans hWB hk)
  have z : ∀ x : R, K.mul K.zero x = K.zero := fun x => by lib_ring
  refine ⟨fun k => K.mul (co K W k) (F.inv (co K B k)), fun m => ?_, fun m => ?_, fun k => ?_⟩
  · cases Nat.lt_or_ge (m + 1) B.length with
    | inl hm => exact FlowIter.div_le K O F _ _ _ _ (Bnn m) (Bnn (m + 1)) (Bne m (Nat.lt_of_succ_lt hm)) (Bne (m + 1) hm) (hlr m)
    | inr hm =>
      show O.le (K.mul (co K W (m + 1)) (F.inv (co K B (m + 1)))) (K.mul (co K W m) (F.inv (co K B m)))
      rw [Wout (m + 1) hm, z]
      cases Nat.lt_or_ge m B.length with
      | inl h => exact O.mul_nonneg _ _ (hW0 m) (F.inv_pos _ (Bnn m) (Bne m h))
      | inr h => rw [Wout m h, z]; exact O.le_refl _
  · show O.le K.zero (K.mul (co K W m) (F.inv (co K B m)))
    cases Nat.lt_or_ge m B.length with
    | inl h => exact O.mul_nonneg _ _ (hW0 m) (F.inv_pos _ (Bnn m) (Bne m h))
    | inr h => rw [Wout m h, z]; exact O.le_refl _
  · show co K W k = K.mul (co K B k) (K.mul (co K W k) (F.inv (co K B k)))
    cases Nat.lt_or_ge k B.length with
    | inl h =>
      have e := F.mul_inv _ (Bne k h)
      have r : K.mul (co K B k) (K.mul (co K W k) (F.inv (co K B k))) = K.mul (co K W k) (K.mul (co K B k) (F.inv (co K B k))) := by
        lib_ring
      rw [r, e]; lib_ring
    | inr h => rw [Wout k h]; lib_ring

/-- **one MK step keeps X ≼_LR Y when |X| ≤ |Y|** (any coupling) -/
theorem mk_cmp_len (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X Y : List R) (hXg : L1Full.Good K O X)
    (hYg : L1Full.Good K O Y) (a b : Nat) (hX : X.length = a + 2) (hY : Y.length = b + 2) (hab : a ≤ b)
    (haY : FlowStep.ANoninc K O Y) (hb : FlowCmp.Below K O X Y) :
    FlowCmp.Below K O (FlowStep.mk K O F X a) (FlowStep.mk K O F Y b) := by
  obtain ⟨g, gd, gn, gx⟩ := hb
  have hZX : (L1Full.prodL K X a).length = 2 * a + 1 + 2 := HeatSecondStep.len_prodL K X a
  have hZY : (L1Full.prodL K Y b).length = 2 * b + 1 + 2 := HeatSecondStep.len_prodL K Y b
  have ZXg := L1Full.Good_prod K O X hXg a hX F
  have ZYg := L1Full.Good_prod K O Y hYg b hY F
  have c1 : ∀ n, O.le (K.mul (co K (L1Full.prodL K X a) (n + 1)) (co K (L1Full.prodL K Y b) n))
      (K.mul (co K (L1Full.prodL K X a) n) (co K (L1Full.prodL K Y b) (n + 1))) := fun n => by
    rw [L1Full.co_prodL K X a hX, L1Full.co_prodL K X a hX, L1Full.co_prodL K Y b hY, L1Full.co_prodL K Y b hY]
    exact l1_len K O F X Y hXg hYg a b hX hY hab g gd gn gx n
  obtain ⟨g1, g1d, g1n, g1x⟩ := ratio_len K O F _ _ (by rw [hZX, hZY]; exact step_le hab 3) ZYg ZXg.1 c1
  have c2 : ∀ n, O.le (K.mul (co K (FlowStep.Ysq K X a) (n + 1)) (co K (FlowStep.Ysq K Y b) n))
      (K.mul (co K (FlowStep.Ysq K X a) n) (co K (FlowStep.Ysq K Y b) (n + 1))) := fun n => by
    have eX : ∀ t, co K (FlowStep.Ysq K X a) t = cgc K (L1Full.prodL K X a) (L1Full.prodL K X a) t :=
      L1Full.co_prodL K (L1Full.prodL K X a) (2 * a + 1) hZX
    have eY : ∀ t, co K (FlowStep.Ysq K Y b) t = cgc K (L1Full.prodL K Y b) (L1Full.prodL K Y b) t :=
      L1Full.co_prodL K (L1Full.prodL K Y b) (2 * b + 1) hZY
    rw [eX, eX, eY, eY]
    exact l1_len K O F _ _ ZXg ZYg (2 * a + 1) (2 * b + 1) hZX hZY (step_le hab 1) g1 g1d g1n g1x n
  have YXg : L1Full.Good K O (FlowStep.Ysq K X a) := L1Full.Good_prod K O _ ZXg (2 * a + 1) hZX F
  have YYg : L1Full.Good K O (FlowStep.Ysq K Y b) := L1Full.Good_prod K O _ ZYg (2 * b + 1) hZY F
  have c3 := DecLR.dec_LR K O F h1 _ _ 0 YXg.1 YYg.1 (HeatMKClass.w_nn K O F h1 h10) c2
  have mkpos : ∀ k, O.le K.zero (co K (FlowStep.mk K O F X a) k) := fun k => by
    show O.le K.zero (co K (decM K O F 0 (FlowStep.Ysq K X a)) k)
    rw [DimRow.decM_Yd K O F h1 h10]
    exact O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (O.mul_nonneg _ _ (CBLib.sq_nn K O _) (CBLib.sq_nn K O _))
  have mkg := (FlowStep.flow_step K O F h1 h10 Y hYg b hY haY).1
  exact ratio_len K O F _ _ (by rw [FlowStep.len_mk, FlowStep.len_mk]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 4 hab) 5) mkg mkpos c3

/-- both flows in the class, |X| ≤ |Y| and X_k ≼_LR Y_k -/
def Pair (X Y : List R) (a b : Nat) : Prop :=
  L1Full.Good K O X ∧ FlowStep.ANoninc K O X ∧ X.length = a + 2 ∧
  L1Full.Good K O Y ∧ FlowStep.ANoninc K O Y ∧ Y.length = b + 2 ∧ a ≤ b ∧ FlowCmp.Below K O X Y

/-- **X_k ≼_LR Y_k at every step of the two MK flows, for starts of different lengths** -/
theorem cmp_iter_len (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X Y : List R) (a b : Nat) (h0 : Pair K O X Y a b) :
    ∀ k, Pair K O (FlowIter.itX K O F X a k) (FlowIter.itX K O F Y b k) (FlowIter.itM a k) (FlowIter.itM b k)
  | 0 => h0
  | k + 1 => by
    have ⟨xg, xa, xl, yg, ya, yl, ab, bl⟩ := cmp_iter_len h1 h10 X Y a b h0 k
    have fx := FlowStep.flow_step K O F h1 h10 _ xg _ xl xa
    have fy := FlowStep.flow_step K O F h1 h10 _ yg _ yl ya
    exact ⟨fx.1, fx.2, FlowStep.len_mk K O F _ _, fy.1, fy.2, FlowStep.len_mk K O F _ _,
      Nat.add_le_add_right (Nat.mul_le_mul_left 4 ab) 3, mk_cmp_len K O F h1 h10 _ _ xg yg _ _ xl yl ab ya bl⟩

end

/-- the indicator of m < L -/
def ind (K : DetChain.CRing R) : Nat → Nat → R
  | 0, _ => K.zero
  | _ + 1, 0 => K.one
  | L + 1, m + 1 => ind K L m

theorem ind_nn (h1 : O.le K.zero K.one) : ∀ L m, O.le K.zero (ind K L m)
  | 0, _ => O.le_refl _
  | _ + 1, 0 => h1
  | L + 1, m + 1 => ind_nn h1 L m

theorem ind_dec (h1 : O.le K.zero K.one) : ∀ L m, O.le (ind K L (m + 1)) (ind K L m)
  | 0, _ => O.le_refl _
  | L + 1, 0 => by
    show O.le (ind K L 0) K.one
    cases L with
    | zero => exact h1
    | succ L => exact O.le_refl _
  | L + 1, m + 1 => ind_dec h1 L m

theorem ind_lt : ∀ L m, m < L → ind K L m = K.one
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | L + 1, m + 1, h => ind_lt L m (Nat.lt_of_succ_lt_succ h)

theorem ind_ge : ∀ L m, L ≤ m → ind K L m = K.zero
  | 0, _, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | L + 1, m + 1, h => ind_ge L m (Nat.le_of_succ_le_succ h)

/-- **a truncation of a list is below the list** -/
theorem trunc_below (h1 : O.le K.zero K.one) (X Y : List R) (h : ∀ k, k < X.length → co K X k = co K Y k) :
    FlowCmp.Below K O X Y := by
  refine ⟨ind K X.length, ind_dec K O h1 _, ind_nn K O h1 _, fun k => ?_⟩
  cases Nat.lt_or_ge k X.length with
  | inl hk => rw [ind_lt K _ k hk, h k hk]; lib_ring
  | inr hk => rw [ind_ge K _ k hk, HeatLR.co_out K X k hk]; lib_ring

/-- **the flow is monotone in the truncation length of the start** -/
theorem trunc_flow (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X Y : List R) (a b : Nat)
    (hXg : L1Full.Good K O X) (hXa : FlowStep.ANoninc K O X) (hX : X.length = a + 2)
    (hYg : L1Full.Good K O Y) (hYa : FlowStep.ANoninc K O Y) (hY : Y.length = b + 2) (hab : a ≤ b)
    (h : ∀ k, k < X.length → co K X k = co K Y k) (k : Nat) :
    FlowCmp.Below K O (FlowIter.itX K O F X a k) (FlowIter.itX K O F Y b k) :=
  (cmp_iter_len K O F h1 h10 X Y a b ⟨hXg, hXa, hX, hYg, hYa, hY, hab, trunc_below K O h1 X Y h⟩ k).2.2.2.2.2.2.2

end FlowLen

#print axioms FlowLen.one_step_len
#print axioms FlowLen.cgc_cover
#print axioms FlowLen.fac_len
#print axioms FlowLen.cgc_ge_term
#print axioms FlowLen.l1_len
#print axioms FlowLen.ratio_len
#print axioms FlowLen.mk_cmp_len
#print axioms FlowLen.cmp_iter_len
#print axioms FlowLen.trunc_below
#print axioms FlowLen.trunc_flow
