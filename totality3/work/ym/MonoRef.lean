/-
  ym/MonoRef — T45, MK-dec step N1: every truncated reference list whose ratio-of-ratios does not drop is v-good.
  Data: rho nondecreasing, 0 ≤ rho ≤ 1, r_0² ≤ rho_0³, r_{k+1} = rho_k r_k, u_0 = 1, u_{k+1} = r_k u_k, x_k = (k+1) u_k,
  cut after the level N + 2.
    size_all    r_k² ≤ rho_k^(2k+3) at every level
    core_flat   Core with no drop
    core_top    Core at the last level (rho = 0) from κ (1 − rho')² ≥ 1
    mono_good   **the cut list is L1Full.Good** if (N+1)(1 − rho_N)² ≥ 1
    mono_anon   and FlowStep.ANoninc if r_0 ≤ 1
    two_good    the two-slope list (rho = a below L, rho = b from L on, a ≤ b), for all such a, b, L
  Lean 4 core only, no axioms.
-/
import ym.TuranAll

namespace MonoRef

open YMChain LinkIntegral SU2Char UVRec HeatPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- f below M, zero from M on -/
def cut : Nat → (Nat → R) → Nat → R
  | 0, _, _ => K.zero
  | _ + 1, f, 0 => f 0
  | M + 1, f, k + 1 => cut M (fun i => f (i + 1)) k

theorem cut_lt : ∀ (M : Nat) (f : Nat → R) (k : Nat), k < M → cut K M f k = f k
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, 0, _ => rfl
  | M + 1, f, k + 1, h => cut_lt M (fun i => f (i + 1)) k (Nat.lt_of_succ_lt_succ h)

theorem cut_ge : ∀ (M : Nat) (f : Nat → R) (k : Nat), M ≤ k → cut K M f k = K.zero
  | 0, _, _, _ => rfl
  | _ + 1, _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | M + 1, f, k + 1, h => cut_ge M (fun i => f (i + 1)) k (Nat.le_of_succ_le_succ h)

theorem eq_of_le : ∀ a b : Nat, a ≤ b → b ≤ a → a = b
  | 0, 0, _, _ => rfl
  | 0, _ + 1, _, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, 0, h, _ => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h, h' => congrArg Nat.succ (eq_of_le a b (Nat.le_of_succ_le_succ h) (Nat.le_of_succ_le_succ h'))

/-- the ratios -/
def rs (r0 : R) (ρ : Nat → R) : Nat → R
  | 0 => r0
  | k + 1 => K.mul (ρ k) (rs r0 ρ k)

/-- the coefficients divided by the dimension -/
def us (r : Nat → R) : Nat → R
  | 0 => K.one
  | k + 1 => K.mul (r k) (us r k)

theorem rs_nn (r0 : R) (ρ : Nat → R) (h : O.le K.zero r0) (hρ : ∀ k, O.le K.zero (ρ k)) : ∀ k, O.le K.zero (rs K r0 ρ k)
  | 0 => h
  | k + 1 => O.mul_nonneg _ _ (hρ k) (rs_nn r0 ρ h hρ k)

theorem us_nn (h1 : O.le K.zero K.one) (r : Nat → R) (hr : ∀ k, O.le K.zero (r k)) : ∀ k, O.le K.zero (us K r k)
  | 0 => h1
  | k + 1 => O.mul_nonneg _ _ (hr k) (us_nn h1 r hr k)

theorem rs_le (h1 : O.le K.zero K.one) (r0 : R) (ρ : Nat → R) (h : O.le r0 K.one) (hρ : ∀ k, O.le K.zero (ρ k))
    (hρ1 : ∀ k, O.le (ρ k) K.one) : ∀ k, O.le (rs K r0 ρ k) K.one
  | 0 => h
  | k + 1 => by
    have s := O.mul_le_mul_right _ _ _ (rs_le h1 r0 ρ h hρ hρ1 k) (hρ k)
    show O.le (K.mul (ρ k) (rs K r0 ρ k)) K.one
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (hρ1 k)))
    · lib_ring
    · lib_ring

theorem rs_ne (F : OField.OF K O) (h10 : K.one ≠ K.zero) (r0 : R) (ρ : Nat → R) (h : r0 ≠ K.zero) (hρ : ∀ k, ρ k ≠ K.zero) :
    ∀ k, rs K r0 ρ k ≠ K.zero
  | 0 => h
  | k + 1 => FlowStep.mul_ne K O F h10 _ _ (hρ k) (rs_ne F h10 r0 ρ h hρ k)

theorem us_ne (F : OField.OF K O) (h10 : K.one ≠ K.zero) (r : Nat → R) (hr : ∀ k, r k ≠ K.zero) : ∀ k, us K r k ≠ K.zero
  | 0 => h10
  | k + 1 => FlowStep.mul_ne K O F h10 _ _ (hr k) (us_ne F h10 r hr k)

theorem cN_ne (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (k : Nat) : cN K (k + 1) ≠ K.zero := by
  intro e
  have s := SU2CharExp.cN_nn K O h1 k
  have t : O.le K.one (cN K (k + 1)) := by
    rw [TuranAll.suc]
    exact of_cert K O _ _ _ s (by lib_ring)
  rw [e] at t
  exact h10 (O.le_antisymm _ _ t h1)

/-- **the size hypothesis at every level** -/
theorem size_all (h1 : O.le K.zero K.one) (r0 : R) (ρ : Nat → R) (hρ : ∀ k, O.le K.zero (ρ k)) (hm : ∀ k, O.le (ρ k) (ρ (k + 1)))
    (h0 : O.le (K.mul r0 r0) (pwR K (ρ 0) 3)) : ∀ k, O.le (K.mul (rs K r0 ρ k) (rs K r0 ρ k)) (pwR K (ρ k) (k + k + 3))
  | 0 => h0
  | k + 1 => by
    have s := TuranAll.keep_a K O h1 (rs K r0 ρ k) (ρ k) (ρ (k + 1)) (k + k + 3) (hρ k) (hm k) (size_all h1 r0 ρ hρ hm h0 k)
    have e : k + 1 + (k + 1) + 3 = k + k + 3 + 2 := congrArg (fun t => t + 4) (Nat.succ_add k k)
    rw [e]
    exact s

/-- Core when the ratio-of-ratios does not drop -/
theorem core_flat (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (k : Nat) (r ρ ρ' : R) (hρ : O.le K.zero ρ) (hρ1 : O.le ρ K.one)
    (hd : O.le ρ' ρ) (ha : O.le (K.mul r r) (pwR K ρ (k + k + 3))) : TuranAll.Core K O (cN K k) (K.mul r r) ρ ρ' := by
  have hy := to_sub K O _ _ hρ1
  have c := SU2CharExp.cN_nn K O h1 k
  have n := SU2CharExp.cN_nn K O h1 (k + k + 3)
  refine TuranAll.core_drop K O h1 h10 k r ρ ρ' (K.add K.one (K.neg ρ)) K.zero hy hρ (by lib_ring) ha
    (O.le_trans _ _ _ hd (TripleE.le_of_eq' K O _ _ (by lib_ring))) ?_
  unfold TuranAll.Allow
  have w := O.mul_nonneg _ _ (O.mul_nonneg _ _ hy hy) (TMZ.nn_add K O _ _ (O.mul_nonneg _ _ n (TMZ.nn_add K O _ _ n h1))
    (O.mul_nonneg _ _ (TMZ.nn_add K O _ _ n n) (O.mul_nonneg _ _ c (TMZ.nn_add K O _ _ c (TMZ.nn_add K O _ _ h1 h1)))))
  exact of_cert K O _ _ _ w (by lib_ring)

/-- **Core at the last level of a cut list** -/
theorem core_top (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (k : Nat) (r2 ρ' : R) (hρ : O.le K.zero ρ') (hρ1 : O.le ρ' K.one)
    (ha : O.le r2 (pwR K ρ' (k + k + 3)))
    (hl : O.le K.one (K.mul (cN K k) (K.mul (K.add K.one (K.neg ρ')) (K.add K.one (K.neg ρ'))))) :
    TuranAll.Core K O (cN K k) r2 K.zero ρ' := by
  have hy := to_sub K O _ _ hρ1
  have c := SU2CharExp.cN_nn K O h1 k
  have b := TuranSeg.bern K O h1 ρ' (K.add K.one (K.neg ρ')) hρ hy (by lib_ring) (k + k + 3)
  rw [TuranAll.level_n] at b
  have l := to_sub K O _ _ hl
  generalize pwR K ρ' (k + k + 3) = P at b ha
  generalize cN K k = κ at b c l ⊢
  unfold TuranAll.Core
  have two := TMZ.nn_add K O _ _ h1 h1
  have n3 := TMZ.nn_add K O _ _ (TMZ.nn_add K O _ _ c c) (TMZ.nn_add K O _ _ two h1)
  have k2 := TMZ.nn_add K O _ _ c two
  have N1 : O.le K.one (K.add K.one (K.mul (K.add (K.add κ κ) (K.add (K.add K.one K.one) K.one)) (K.add K.one (K.neg ρ')))) :=
    of_cert K O _ _ _ (O.mul_nonneg _ _ n3 hy) (by lib_ring)
  generalize hN : K.add K.one (K.mul (K.add (K.add κ κ) (K.add (K.add K.one K.one) K.one)) (K.add K.one (K.neg ρ'))) = N at b N1
  have N0 : O.le K.zero N := O.le_trans _ _ _ h1 N1
  have Nne : N ≠ K.zero := fun e => h10 (O.le_antisymm _ _ (by rw [← e]; exact N1) h1)
  apply O.pos_cancel _ _ N N0 Nne
  have sq := O.mul_nonneg _ _ k2 k2
  have s1 := O.mul_le_mul_right _ _ _ (O.mul_le_mul_right _ _ _ ha sq) N0
  have s2 := O.mul_le_mul_right _ _ _ b sq
  have w1 := TMZ.nn_add K O _ _ (O.mul_nonneg _ _ n3 hy) (O.mul_nonneg _ _ (O.mul_nonneg _ _ c k2) hy)
  have w2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ n3 k2) l
  have w3 := TMZ.nn_add K O _ _ h1 (O.mul_nonneg _ _ k2 (TMZ.nn_add K O _ _ c h1))
  have w := TMZ.nn_add K O _ _ (TMZ.nn_add K O _ _ w1 w2) w3
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s1 (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_)
    (O.le_trans _ _ _ s2 ?_)))
  · lib_ring
  · lib_ring
  · rw [← hN]
    exact of_cert K O _ _ _ w (by lib_ring)

/-- Core above the last level -/
theorem core_out (h1 : O.le K.zero K.one) (κ ρ : R) (hκ : O.le K.zero κ) : TuranAll.Core K O κ (K.mul K.zero K.zero) ρ K.zero := by
  unfold TuranAll.Core
  have w := O.mul_nonneg _ _ (TMZ.nn_add K O _ _ hκ h1) (TMZ.nn_add K O _ _ hκ h1)
  exact of_cert K O _ _ _ w (by lib_ring)

/-- the cut list x_k = (k+1) u_k, k ≤ N + 2 -/
def refL (r0 : R) (ρ : Nat → R) (N : Nat) : List R :=
  ListRow.listF (fun k => K.mul (cN K (k + 1)) (us K (rs K r0 ρ) k)) 0 (N + 3)

theorem len_refL (r0 : R) (ρ : Nat → R) (N : Nat) : (refL K r0 ρ N).length = N + 3 := OneStep.len_listF _ _ _

theorem co_refL (r0 : R) (ρ : Nat → R) (N k : Nat) :
    co K (refL K r0 ρ N) k = K.mul (cN K (k + 1)) (cut K (N + 3) (us K (rs K r0 ρ)) k) := by
  cases Nat.lt_or_ge k (N + 3) with
  | inl h =>
    rw [cut_lt K _ _ _ h]
    unfold refL
    rw [ListRow.co_listF K _ _ 0 k h, Nat.zero_add]
  | inr h =>
    rw [cut_ge K _ _ _ h, HeatLR.co_out K (refL K r0 ρ N) k (by rw [len_refL]; exact h)]
    lib_ring

theorem cut_nn (M : Nat) (f : Nat → R) (hf : ∀ k, O.le K.zero (f k)) (k : Nat) : O.le K.zero (cut K M f k) := by
  cases Nat.lt_or_ge k M with
  | inl h => rw [cut_lt K _ _ _ h]; exact hf k
  | inr h => rw [cut_ge K _ _ _ h]; exact O.le_refl _

theorem cut_u (r : Nat → R) (N k : Nat) :
    cut K (N + 3) (us K r) (k + 1) = K.mul (cut K (N + 2) r k) (cut K (N + 3) (us K r) k) := by
  cases Nat.lt_or_ge k (N + 2) with
  | inl h => rw [cut_lt K _ _ _ (Nat.succ_lt_succ h), cut_lt K _ _ _ h, cut_lt K _ _ _ (Nat.lt_succ_of_lt h)]; rfl
  | inr h => rw [cut_ge K _ _ _ (Nat.succ_le_succ h), cut_ge K _ _ _ h]; lib_ring

theorem cut_r (r0 : R) (ρ : Nat → R) (N k : Nat) :
    cut K (N + 2) (rs K r0 ρ) (k + 1) = K.mul (cut K (N + 1) ρ k) (cut K (N + 2) (rs K r0 ρ) k) := by
  cases Nat.lt_or_ge k (N + 1) with
  | inl h => rw [cut_lt K _ _ _ (Nat.succ_lt_succ h), cut_lt K _ _ _ h, cut_lt K _ _ _ (Nat.lt_succ_of_lt h)]; rfl
  | inr h => rw [cut_ge K _ _ _ (Nat.succ_le_succ h), cut_ge K _ _ _ h]; lib_ring

/-- **every cut list with nondecreasing ratio-of-ratios is v-good** -/
theorem mono_good (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (r0 : R) (ρ : Nat → R) (N : Nat)
    (hr0 : O.le K.zero r0) (hrn : r0 ≠ K.zero) (hρ : ∀ k, O.le K.zero (ρ k)) (hρn : ∀ k, ρ k ≠ K.zero)
    (hρ1 : ∀ k, O.le (ρ k) K.one) (hm : ∀ k, O.le (ρ k) (ρ (k + 1))) (h0 : O.le (K.mul r0 r0) (pwR K (ρ 0) 3))
    (hl : O.le K.one (K.mul (cN K (N + 1)) (K.mul (K.add K.one (K.neg (ρ N))) (K.add K.one (K.neg (ρ N)))))) :
    L1Full.Good K O (refL K r0 ρ N) := by
  have sz := size_all K O h1 r0 ρ hρ hm h0
  refine TuranAll.good_core K O (refL K r0 ρ N) (cut K (N + 3) (us K (rs K r0 ρ))) (cut K (N + 2) (rs K r0 ρ)) (cut K (N + 1) ρ)
    (co_refL K r0 ρ N) (cut_u K (rs K r0 ρ) N) (cut_r K r0 ρ N) h1
    (cut_nn K O _ _ (us_nn K O h1 _ (rs_nn K O r0 ρ hr0 hρ))) ?_ (ρ 0) ?_ ?_
  · intro k hk
    rw [len_refL] at hk
    rw [co_refL, cut_lt K _ _ _ hk]
    exact FlowStep.mul_ne K O F h10 _ _ (cN_ne K O h1 h10 k) (us_ne K O F h10 _ (rs_ne K O F h10 r0 ρ hrn hρn) k)
  · rw [cut_lt K _ _ _ (Nat.zero_lt_succ _), cut_lt K _ _ _ (Nat.zero_lt_succ _)]
    exact TuranAll.core_base K O h1 h10 r0 (ρ 0) (K.add K.one (K.neg (ρ 0))) (to_sub K O _ _ (hρ1 0)) (hρ 0) (by lib_ring) h0
  · intro m
    cases Nat.lt_or_ge (m + 1) (N + 1) with
    | inl h =>
      rw [cut_lt K _ _ _ h, cut_lt K _ _ _ (Nat.lt_succ_of_lt h), cut_lt K _ _ _ (Nat.lt_of_succ_lt h)]
      exact core_flat K O h1 h10 (m + 1) _ _ _ (hρ _) (hρ1 _) (hm m) (sz (m + 1))
    | inr h =>
      rw [cut_ge K (N + 1) ρ (m + 1) h]
      cases Nat.lt_or_ge (m + 1) (N + 2) with
      | inl h2 =>
        have e : m = N := eq_of_le _ _ (Nat.le_of_succ_le_succ (Nat.le_of_lt_succ h2)) (Nat.le_of_succ_le_succ h)
        subst e
        rw [cut_lt K _ _ _ h2, cut_lt K _ _ _ (Nat.lt_succ_self m)]
        have s := TuranAll.keep_a K O h1 (rs K r0 ρ m) (ρ m) (ρ m) (m + m + 3) (hρ m) (O.le_refl _) (sz m)
        have e : m + 1 + (m + 1) + 3 = m + m + 3 + 2 := congrArg (fun t => t + 4) (Nat.succ_add m m)
        refine core_top K O h1 h10 (m + 1) _ (ρ m) (hρ m) (hρ1 m) ?_ hl
        rw [e]
        exact s
      | inr h2 =>
        rw [cut_ge K _ _ _ h2, cut_ge K _ _ _ (Nat.le_of_succ_le_succ h2)]
        exact core_out K O h1 _ _ (SU2CharExp.cN_nn K O h1 _)

/-- **and a_n = x_n/(n+1) is nonincreasing** -/
theorem mono_anon (h1 : O.le K.zero K.one) (r0 : R) (ρ : Nat → R) (N : Nat) (hr0 : O.le K.zero r0) (hr1 : O.le r0 K.one)
    (hρ : ∀ k, O.le K.zero (ρ k)) (hρ1 : ∀ k, O.le (ρ k) K.one) : FlowStep.ANoninc K O (refL K r0 ρ N) := by
  refine TuranAll.anon_core K O (refL K r0 ρ N) (cut K (N + 3) (us K (rs K r0 ρ))) (cut K (N + 2) (rs K r0 ρ))
    (co_refL K r0 ρ N) (cut_u K (rs K r0 ρ) N) h1 (cut_nn K O _ _ (us_nn K O h1 _ (rs_nn K O r0 ρ hr0 hρ))) ?_
  intro k
  cases Nat.lt_or_ge k (N + 2) with
  | inl h => rw [cut_lt K _ _ _ h]; exact rs_le K O h1 r0 ρ hr1 hρ hρ1 k
  | inr h => rw [cut_ge K _ _ _ h]; exact h1

/-- a below L, b from L on -/
def step (a b : R) : Nat → Nat → R
  | 0, _ => b
  | _ + 1, 0 => a
  | L + 1, k + 1 => step a b L k

theorem step_or (a b : R) : ∀ L k, step a b L k = a ∨ step a b L k = b
  | 0, _ => Or.inr rfl
  | _ + 1, 0 => Or.inl rfl
  | L + 1, k + 1 => step_or a b L k

theorem step_mono (a b : R) (h : O.le a b) : ∀ L k, O.le (step a b L k) (step a b L (k + 1))
  | 0, _ => O.le_refl _
  | L + 1, 0 => by
    show O.le a (step a b L 0)
    cases step_or a b L 0 with
    | inl e => rw [e]; exact O.le_refl _
    | inr e => rw [e]; exact h
  | L + 1, k + 1 => step_mono a b h L k

/-- **the two-slope list is v-good**: ratio-of-ratios a up to level L, then b ≥ a (heat-parallel tail for b = p0²) -/
theorem two_good (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (r0 a b : R) (L N : Nat)
    (hr0 : O.le K.zero r0) (hrn : r0 ≠ K.zero) (ha : O.le K.zero a) (han : a ≠ K.zero) (hbn : b ≠ K.zero)
    (hab : O.le a b) (hb1 : O.le b K.one) (h0 : O.le (K.mul r0 r0) (pwR K a 3))
    (hl : O.le K.one (K.mul (cN K (N + 1)) (K.mul (K.add K.one (K.neg b)) (K.add K.one (K.neg b))))) (hLN : L ≤ N) :
    L1Full.Good K O (refL K r0 (step a b L) N) := by
  have hb := O.le_trans _ _ _ ha hab
  have top : ∀ L k, L ≤ k → step a b L k = b := by
    intro L
    induction L with
    | zero => intro k _; rfl
    | succ L ih =>
      intro k h
      cases k with
      | zero => exact absurd h (Nat.not_succ_le_zero _)
      | succ k => exact ih k (Nat.le_of_succ_le_succ h)
  refine mono_good K O F h1 h10 r0 (step a b L) N hr0 hrn ?_ ?_ ?_ (step_mono K O a b hab L) ?_ ?_
  · intro k
    cases step_or a b L k with
    | inl e => rw [e]; exact ha
    | inr e => rw [e]; exact hb
  · intro k
    cases step_or a b L k with
    | inl e => rw [e]; exact han
    | inr e => rw [e]; exact hbn
  · intro k
    cases step_or a b L k with
    | inl e => rw [e]; exact O.le_trans _ _ _ hab hb1
    | inr e => rw [e]; exact hb1
  · cases step_or a b L 0 with
    | inl e => rw [e]; exact h0
    | inr e => rw [e]; exact O.le_trans _ _ _ h0 (TuranAll.pw_mono K O h1 a b ha hab 3)
  · rw [top L N hLN]; exact hl

end MonoRef

#print axioms MonoRef.cut_lt
#print axioms MonoRef.cut_ge
#print axioms MonoRef.eq_of_le
#print axioms MonoRef.rs_nn
#print axioms MonoRef.us_nn
#print axioms MonoRef.rs_le
#print axioms MonoRef.rs_ne
#print axioms MonoRef.us_ne
#print axioms MonoRef.cN_ne
#print axioms MonoRef.size_all
#print axioms MonoRef.core_flat
#print axioms MonoRef.core_top
#print axioms MonoRef.core_out
#print axioms MonoRef.len_refL
#print axioms MonoRef.co_refL
#print axioms MonoRef.cut_nn
#print axioms MonoRef.cut_u
#print axioms MonoRef.cut_r
#print axioms MonoRef.mono_good
#print axioms MonoRef.mono_anon
#print axioms MonoRef.step_or
#print axioms MonoRef.step_mono
#print axioms MonoRef.two_good
