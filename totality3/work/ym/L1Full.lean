/-
  ym/L1Full — T45, G44-L1 assembly for equal-length lists. Pairwise row comparisons from consecutive ones (zero rows
  form a prefix), and the one-factor step X·B ≼_LR Y·B for any v-monotone list B, every level n.
  Lean 4 core only, no axioms.
-/
import ym.OneStep
import ym.CgSplit

namespace L1Full

open YMChain LinkIntegral SU2Char QBinom HeatPair MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- pairwise from consecutive, when the zero rows form a prefix [0, s) -/
theorem pairwise (F : OField.OF K O) (P Q : Nat → R) (hP : ∀ m, O.le K.zero (P m)) (hQ : ∀ m, O.le K.zero (Q m))
    (s M : Nat) (hz : ∀ m, m < s → P m = K.zero ∧ Q m = K.zero) (hne : ∀ m, s ≤ m → m < M → P m ≠ K.zero)
    (hc : ∀ m, O.le (K.mul (Q m) (P (m + 1))) (K.mul (Q (m + 1)) (P m))) :
    ∀ i k, i + k ≤ M → O.le (K.mul (Q i) (P (i + k))) (K.mul (Q (i + k)) (P i))
  | i, 0, _ => by rw [Nat.add_zero, K.mul_comm]; exact O.le_refl _
  | i, k + 1, hk => by
    cases Nat.lt_or_ge i s with
    | inl hi =>
      rw [(hz i hi).1, (hz i hi).2, K.mul_comm K.zero, DetChain.mul_zero, DetChain.mul_zero]; exact O.le_refl _
    | inr hi =>
      have ih := pairwise F P Q hP hQ s M hz hne hc i k (Nat.le_of_succ_le hk)
      have c := hc (i + k)
      show O.le (K.mul (Q i) (P (i + k + 1))) (K.mul (Q (i + k + 1)) (P i))
      apply GridQ.cancel K O F (P (i + k)) _ _ (hP _) (hne _ (Nat.le_trans hi (Nat.le_add_right _ _)) hk)
      have s1 := O.mul_le_mul_right _ _ _ ih (hP (i + k + 1))
      have s2 := O.mul_le_mul_right _ _ _ c (hP i)
      refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s1 (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_)
        (O.le_trans _ _ _ s2 (TripleE.le_of_eq' K O _ _ ?_)))) <;> lib_ring

theorem P_ge_first (f : Nat → R) (hf : ∀ j, O.le K.zero (f j)) (c : Nat) : ∀ l, O.le (f c) (Window.P K f c (l + 1))
  | 0 => by show O.le (f c) (K.add K.zero (f (c + 2 * 0))); rw [show K.add K.zero (f (c + 2 * 0)) = f c by rw [Nat.mul_zero, Nat.add_zero]; lib_ring]; exact O.le_refl _
  | l + 1 => by rw [Window.P_succ]; exact O.le_trans _ _ _ (P_ge_first f hf c l) (HeatV.le_add_nn K O _ _ (hf _))

theorem P_zero_far (b : List R) (c : Nat) (hc : b.length ≤ c) : ∀ l, Window.P K (co K b) c l = K.zero
  | 0 => rfl
  | l + 1 => by
    rw [Window.P_succ, P_zero_far b c hc l, HeatLR.co_out K b _ (Nat.le_trans hc (Nat.le_add_right _ _))]; lib_ring

theorem cancel_add : ∀ m a b : Nat, m + a = m + b → a = b
  | 0, a, b, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | m + 1, a, b, h => cancel_add m a b (Nat.succ.inj (by show m + a + 1 = m + b + 1; rw [show m + a + 1 = m + 1 + a by lib_nat, show m + b + 1 = m + 1 + b by lib_nat]; exact h))

theorem cancel_le : ∀ m a b : Nat, m + a ≤ m + b → a ≤ b
  | 0, a, b, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | m + 1, a, b, h => cancel_le m a b (Nat.le_of_succ_le_succ (by show m + a + 1 ≤ m + b + 1; rw [show m + a + 1 = m + 1 + a by lib_nat, show m + b + 1 = m + 1 + b by lib_nat]; exact h))

/-- row sums are ≥ the first window entry, and vanish when the window starts past the list -/
theorem Psi_ge (b : List R) (hb : ∀ j, O.le K.zero (co K b j)) (m n : Nat) :
    (m ≤ n → ∀ e, n = m + e → O.le (co K b e) (CgWindow.Psi K b m n)) ∧
    (n ≤ m → ∀ d, m = n + d → O.le (co K b d) (CgWindow.Psi K b m n)) := by
  constructor
  · intro _ e he; subst he; rw [CgWindow.Psi_lo]; exact P_ge_first K O _ hb e m
  · intro _ d hd; subst hd; rw [CgWindow.Psi_hi]; exact P_ge_first K O _ hb d n

theorem ne_of_ge (x y : R) (hx : O.le K.zero x) (hxy : O.le x y) (hne : x ≠ K.zero) : y ≠ K.zero := by
  intro e; rw [e] at hxy; exact hne (O.le_antisymm _ _ hxy hx)

/-- **one bond-moving factor, equal lengths**: X·B ≼_LR Y·B at every level n, for B any v-monotone list
  at least as long as X, Y -/
theorem one_step_eq (F : OField.OF K O) (B : List R) (hb : ∀ j, O.le K.zero (co K B j))
    (hpos : ∀ j, j < B.length → co K B j ≠ K.zero) (hv : ∀ m, HalfRatio.VV K O (co K B) m)
    (h0 : O.le (K.mul (co K B 1) (co K B 1)) (K.mul (K.add (co K B 0) (co K B 2)) (co K B 0)))
    (M : Nat) (hM : M + 1 ≤ B.length) (Xl Yl : List R) (hX : Xl.length = M + 1) (hYl : Yl.length = M + 1)
    (g : Nat → R) (hg : ∀ m, O.le (g (m + 1)) (g m)) (hg0 : ∀ m, O.le K.zero (g m))
    (hxy : ∀ k, co K Xl k = K.mul (co K Yl k) (g k)) (hy : ∀ k, O.le K.zero (co K Yl k)) (n : Nat) :
    O.le (K.mul (cgc K Xl B (n + 1)) (cgc K Yl B n)) (K.mul (cgc K Xl B n) (cgc K Yl B (n + 1))) := by
  let Pm := fun m => CgWindow.Psi K B m n
  let Qm := fun m => CgWindow.Psi K B m (n + 1)
  have hP : ∀ m, O.le K.zero (Pm m) := fun m => OneStep.Psi_nn' K O B hb m n
  have hQ : ∀ m, O.le K.zero (Qm m) := fun m => OneStep.Psi_nn' K O B hb m (n + 1)
  have hc : ∀ m, O.le (K.mul (Qm m) (Pm (m + 1))) (K.mul (Qm (m + 1)) (Pm m)) := fun m => by
    have d := OneStep.det_nn_t K O F B hb hpos hv h0 m n
    have d' : O.le K.zero (K.add (K.mul (Qm (m + 1)) (Pm m)) (K.neg (K.mul (Qm m) (Pm (m + 1))))) := d
    have := O.add_le_add _ _ _ _ d' (O.le_refl (K.mul (Qm m) (Pm (m + 1))))
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ ?_)) <;> lib_ring
  -- zero prefix
  have nonz : ∀ m, m ≤ M → (∀ e, n = m + e → e < B.length) → Pm m ≠ K.zero := by
    intro m hm hst
    cases Nat.lt_or_ge n m with
    | inl hl =>
      have ⟨d, hd⟩ := L1Zero.ex_add n m (Nat.le_of_lt hl)
      have g1 := (Psi_ge K O B hb m n).2 (Nat.le_of_lt hl) d hd
      have hdm : d ≤ m := by rw [hd]; exact Nat.le_add_left d n
      exact ne_of_ge K O _ _ (hb d) g1 (hpos d (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_trans hdm hm)) hM))
    | inr hg =>
      have ⟨e, he⟩ := L1Zero.ex_add m n hg
      have g1 := (Psi_ge K O B hb m n).1 hg e he
      exact ne_of_ge K O _ _ (hb e) g1 (hpos e (hst e he))
  have zer : ∀ m e, B.length ≤ e → CgWindow.Psi K B m (m + e) = K.zero := by
    intro m e h
    rw [CgWindow.Psi_lo]; exact P_zero_far K B e h (m + 1)
  have nz : ∃ s, (∀ m, m < s → Pm m = K.zero ∧ Qm m = K.zero) ∧ (∀ m, s ≤ m → m ≤ M → Pm m ≠ K.zero) := by
    cases Nat.lt_or_ge n B.length with
    | inl hl =>
      refine ⟨0, fun m h => absurd h (Nat.not_lt_zero _), fun m _ hm => nonz m hm (fun e he => ?_)⟩
      exact Nat.lt_of_le_of_lt (by rw [he]; exact Nat.le_add_left e m) hl
    | inr hg =>
      have ⟨t, ht⟩ := L1Zero.ex_add B.length n hg
      refine ⟨t + 1, fun m hm => ?_, fun m hs hm => nonz m hm (fun e he => ?_)⟩
      · have ⟨u, hu⟩ := L1Zero.ex_add m t (Nat.le_of_lt_succ hm)
        have e1 : n = m + (B.length + u) := by rw [ht, hu]; lib_nat
        have e2 : n + 1 = m + (B.length + u + 1) := by rw [e1]; lib_nat
        refine ⟨?_, ?_⟩
        · show CgWindow.Psi K B m n = K.zero
          rw [e1]; exact zer m _ (Nat.le_add_right _ _)
        · show CgWindow.Psi K B m (n + 1) = K.zero
          rw [e2]; exact zer m _ (Nat.le_trans (Nat.le_add_right _ u) (Nat.le_succ _))
      · have ⟨v, hv'⟩ := L1Zero.ex_add (t + 1) m hs
        have q : t + (v + e + 1) = t + B.length := by
          rw [show t + (v + e + 1) = (t + 1 + v) + e by lib_nat, ← hv', ← he, ht]; lib_nat
        have q2 := cancel_add t _ _ q
        rw [← q2]; exact Nat.lt_succ_of_le (Nat.le_add_left e v)
  have ⟨s, hz, hne⟩ := nz
  have pw := pairwise K O F Pm Qm hP hQ s M hz (fun m hs hm => hne m hs (Nat.le_of_lt hm)) hc
  have of := OneFactor.one_factor_pw K O (fun k => K.mul (co K Yl k) (Qm k)) (fun k => K.mul (co K Yl k) (Pm k)) g (M + 1)
    (fun i j hij hj => by
      have ⟨k, e⟩ := L1Zero.ex_add i j (Nat.le_of_lt hij)
      have t := pw i k (by rw [← e]; exact Nat.le_of_lt_succ hj)
      rw [← e] at t
      have u := O.mul_le_mul_right _ _ _ t (O.mul_nonneg _ _ (hy i) (hy j))
      refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ u (TripleE.le_of_eq' K O _ _ ?_)) <;> lib_ring)
    hg hg0
  rw [OneStep.cgc_sum K Xl B M (n + 1) hX, OneStep.cgc_sum K Yl B M n hYl, OneStep.cgc_sum K Xl B M n hX,
    OneStep.cgc_sum K Yl B M (n + 1) hYl]
  have ex : ∀ t, sumN K (fun j => K.mul (co K Xl j) (CgWindow.Psi K B j t)) (M + 1)
      = sumN K (fun k => K.mul (K.mul (co K Yl k) (CgWindow.Psi K B k t)) (g k)) (M + 1) :=
    fun t => sumN_ext K _ _ (fun k => by rw [hxy]; lib_ring) _
  rw [ex, ex]
  exact of

theorem dist_symm : ∀ j k, CgSplit.dist j k = CgSplit.dist k j
  | 0, 0 => rfl
  | 0, k + 1 => rfl
  | j + 1, 0 => rfl
  | j + 1, k + 1 => dist_symm j k

theorem cancel_add_r : ∀ c a b : Nat, a + c = b + c → a = b
  | c, a, b, h => cancel_add c a b (by rw [Nat.add_comm c a, Nat.add_comm c b]; exact h)

theorem cg_comm (j k n : Nat) : Fusion.cg j k n = Fusion.cg k j n := by
  have h1 := CgSplit.cg_split j k n
  have h2 := CgSplit.cg_split k j n
  rw [dist_symm k j, Nat.add_comm k j, ← h1] at h2
  exact (cancel_add_r _ _ _ h2).symm

theorem cgc_comm (a b : List R) (n : Nat) : cgc K a b n = cgc K b a n := by
  show dot K 0 a (fun j => dot K 0 b (fun k => cN K (Fusion.cg j k n))) = dot K 0 b (fun j => dot K 0 a (fun k => cN K (Fusion.cg j k n)))
  rw [dot_swap K (fun j k => cN K (Fusion.cg j k n))]
  exact dot_ext K _ _ (fun k => dot_ext K _ _ (fun j => by rw [cg_comm]) 0 a) 0 b

/-- a list is "v-good": nonnegative, nonzero within its length, truncated coefficient function v-monotone, base condition -/
def Good (b : List R) : Prop :=
  (∀ j, O.le K.zero (co K b j)) ∧ (∀ j, j < b.length → co K b j ≠ K.zero) ∧ (∀ m, HalfRatio.VV K O (co K b) m) ∧
    O.le (K.mul (co K b 1) (co K b 1)) (K.mul (K.add (co K b 0) (co K b 2)) (co K b 0))

/-- **L1 (bond moving preserves the LR comparison)**: X = Y·g with g nonincreasing, X and Y v-good of equal length:
  X·X ≼_LR Y·Y at level n (wherever (X·Y)_n ≠ 0) -/
theorem l1 (F : OField.OF K O) (Xl Yl : List R) (hXg : Good K O Xl) (hYg : Good K O Yl) (M : Nat)
    (hX : Xl.length = M + 1) (hYl : Yl.length = M + 1)
    (g : Nat → R) (hg : ∀ m, O.le (g (m + 1)) (g m)) (hg0 : ∀ m, O.le K.zero (g m))
    (hxy : ∀ k, co K Xl k = K.mul (co K Yl k) (g k)) (n : Nat) (hBn : cgc K Xl Yl n ≠ K.zero) :
    O.le (K.mul (cgc K Xl Xl (n + 1)) (cgc K Yl Yl n)) (K.mul (cgc K Xl Xl n) (cgc K Yl Yl (n + 1))) := by
  have ⟨xb, xp, xv, x0⟩ := hXg
  have ⟨yb, yp, yv, y0⟩ := hYg
  -- step 1: fixed factor X
  have s1 := one_step_eq K O F Xl xb xp xv x0 M (by rw [hX]; exact Nat.le_refl _) Xl Yl hX hYl g hg hg0 hxy yb n
  -- step 2: fixed factor Y
  have s2 := one_step_eq K O F Yl yb yp yv y0 M (by rw [hYl]; exact Nat.le_refl _) Xl Yl hX hYl g hg hg0 hxy yb n
  rw [cgc_comm K Yl Xl, cgc_comm K Yl Xl] at s1
  have nnB : ∀ t, O.le K.zero (cgc K Xl Yl t) := fun t => by
    rw [OneStep.cgc_sum K Xl Yl M t hX]
    exact OneFactor.sum_nn K O _ (fun j => O.mul_nonneg _ _ (xb j) (OneStep.Psi_nn' K O Yl yb j t)) _
  have nnX : ∀ t, O.le K.zero (cgc K Xl Xl t) := fun t => by
    rw [OneStep.cgc_sum K Xl Xl M t hX]
    exact OneFactor.sum_nn K O _ (fun j => O.mul_nonneg _ _ (xb j) (OneStep.Psi_nn' K O Xl xb j t)) _
  have nnY : ∀ t, O.le K.zero (cgc K Yl Yl t) := fun t => by
    rw [OneStep.cgc_sum K Yl Yl M t hYl]
    exact OneFactor.sum_nn K O _ (fun j => O.mul_nonneg _ _ (yb j) (OneStep.Psi_nn' K O Yl yb j t)) _
  apply GridQ.cancel K O F (cgc K Xl Yl n) _ _ (nnB n) hBn
  have t1 := O.mul_le_mul_right _ _ _ s1 (nnY n)
  have t2 := O.mul_le_mul_right _ _ _ s2 (nnX n)
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ t1 (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_)
    (O.le_trans _ _ _ t2 (TripleE.le_of_eq' K O _ _ ?_)))) <;> lib_ring

/-- (X·Y)_n ≥ X_0 Y_n, so it is nonzero for n within the list length -/
theorem cgc_ge (Xl Yl : List R) (M : Nat) (hX : Xl.length = M + 1) (hx : ∀ j, O.le K.zero (co K Xl j))
    (hy : ∀ j, O.le K.zero (co K Yl j)) (n : Nat) : O.le (K.mul (co K Xl 0) (co K Yl n)) (cgc K Xl Yl n) := by
  rw [OneStep.cgc_sum K Xl Yl M n hX, sumN_shift]
  have e : CgWindow.Psi K Yl 0 (0 + n) = Window.P K (co K Yl) n 1 := CgWindow.Psi_lo K Yl 0 n
  rw [Nat.zero_add] at e
  rw [e]
  have h1 : Window.P K (co K Yl) n 1 = co K Yl n := by show K.add K.zero (co K Yl (n + 2 * 0)) = _; rw [Nat.mul_zero, Nat.add_zero]; lib_ring
  rw [h1]
  exact HeatV.le_add_nn K O _ _ (OneFactor.sum_nn K O _ (fun j => O.mul_nonneg _ _ (hx _) (OneStep.Psi_nn' K O Yl hy _ n)) M)

/-- **L1 at every level inside the list length** -/
theorem l1_in (F : OField.OF K O) (Xl Yl : List R) (hXg : Good K O Xl) (hYg : Good K O Yl) (M : Nat)
    (hX : Xl.length = M + 1) (hYl : Yl.length = M + 1)
    (g : Nat → R) (hg : ∀ m, O.le (g (m + 1)) (g m)) (hg0 : ∀ m, O.le K.zero (g m))
    (hxy : ∀ k, co K Xl k = K.mul (co K Yl k) (g k)) (n : Nat) (hn : n ≤ M) :
    O.le (K.mul (cgc K Xl Xl (n + 1)) (cgc K Yl Yl n)) (K.mul (cgc K Xl Xl n) (cgc K Yl Yl (n + 1))) := by
  have ⟨xb, xp, _, _⟩ := hXg
  have ⟨yb, yp, _, _⟩ := hYg
  have lo := cgc_ge K O Xl Yl M hX xb yb n
  have pos : K.mul (co K Xl 0) (co K Yl n) ≠ K.zero := by
    intro z
    have x0 : co K Xl 0 ≠ K.zero := xp 0 (by rw [hX]; exact Nat.zero_lt_succ _)
    exact yp n (by rw [hYl]; exact Nat.lt_succ_of_le hn) (O.pos_mul_eq_zero _ _ (xb 0) x0 z)
  exact l1 K O F Xl Yl hXg hYg M hX hYl g hg hg0 hxy n (ne_of_ge K O _ _ (O.mul_nonneg _ _ (xb 0) (yb n)) lo pos)

/-- **CG row recursion** (χ₁ acting on either factor): Ψ_{m+1}(j+2) + Ψ_{m+1}(j) = Ψ_m(j+1) + Ψ_{m+2}(j+1) -/
theorem Psi_rec (b : List R) (j m : Nat) :
    K.add (CgWindow.Psi K b (j + 2) (m + 1)) (CgWindow.Psi K b j (m + 1))
      = K.add (CgWindow.Psi K b (j + 1) m) (CgWindow.Psi K b (j + 1) (m + 2)) := by
  cases Nat.lt_or_ge j m with
  | inl hl =>
    have ⟨c, hc⟩ := L1Zero.ex_add (j + 1) m hl
    subst hc
    have e1 : CgWindow.Psi K b (j + 2) (j + 1 + c + 1) = Window.P K (co K b) c (j + 3) := by
      rw [show j + 1 + c + 1 = (j + 2) + c by lib_nat, CgWindow.Psi_lo]
    have e2 : CgWindow.Psi K b j (j + 1 + c + 1) = Window.P K (co K b) (c + 2) (j + 1) := by
      rw [show j + 1 + c + 1 = j + (c + 2) by lib_nat, CgWindow.Psi_lo]
    have e3 : CgWindow.Psi K b (j + 1) (j + 1 + c) = Window.P K (co K b) c (j + 2) := by
      rw [CgWindow.Psi_lo]
    have e4 : CgWindow.Psi K b (j + 1) (j + 1 + c + 2) = Window.P K (co K b) (c + 2) (j + 2) := by
      rw [show j + 1 + c + 2 = (j + 1) + (c + 2) by lib_nat, CgWindow.Psi_lo]
    rw [e1, e2, e3, e4, show j + 3 = (j + 2) + 1 from rfl, Window.P_shift K _ c (j + 2), Window.P_shift K _ c (j + 1)]
    lib_ring
  | inr hg =>
    cases Nat.lt_or_ge m j with
    | inl hl =>
      have ⟨d, hd⟩ := L1Zero.ex_add (m + 1) j hl
      subst hd
      have e1 : CgWindow.Psi K b (m + 1 + d + 2) (m + 1) = Window.P K (co K b) (d + 2) (m + 2) := by
        rw [show m + 1 + d + 2 = (m + 1) + (d + 2) by lib_nat, CgWindow.Psi_hi]
      have e2 : CgWindow.Psi K b (m + 1 + d) (m + 1) = Window.P K (co K b) d (m + 2) := by
        rw [CgWindow.Psi_hi]
      have e3 : CgWindow.Psi K b (m + 1 + d + 1) m = Window.P K (co K b) (d + 2) (m + 1) := by
        rw [show m + 1 + d + 1 = m + (d + 2) by lib_nat, CgWindow.Psi_hi]
      have e4 : CgWindow.Psi K b (m + 1 + d + 1) (m + 2) = Window.P K (co K b) d (m + 3) := by
        rw [show m + 1 + d + 1 = (m + 2) + d by lib_nat, CgWindow.Psi_hi]
      rw [e1, e2, e3, e4, show m + 3 = (m + 2) + 1 from rfl, Window.P_shift K _ d (m + 2), Window.P_shift K _ d (m + 1)]
      lib_ring
    | inr hg2 =>
      have e : j = m := Nat.le_antisymm hg2 hg
      subst e
      have e1 : CgWindow.Psi K b (j + 2) (j + 1) = Window.P K (co K b) 1 (j + 2) := by
        rw [show j + 2 = (j + 1) + 1 from rfl, CgWindow.Psi_hi]
      have e2 : CgWindow.Psi K b j (j + 1) = Window.P K (co K b) 1 (j + 1) := CgWindow.Psi_lo K b j 1
      have e3 : CgWindow.Psi K b (j + 1) j = Window.P K (co K b) 1 (j + 1) := CgWindow.Psi_hi K b j 1
      have e4 : CgWindow.Psi K b (j + 1) (j + 2) = Window.P K (co K b) 1 (j + 2) := CgWindow.Psi_lo K b (j + 1) 1
      rw [e1, e2, e3, e4]; lib_ring

/-- χ₁ times a coefficient function: (χ₁x)_0 = x_1, (χ₁x)_{k+1} = x_k + x_{k+2} -/
def chi1f (x : Nat → R) : Nat → R
  | 0 => x 1
  | k + 1 => K.add (x k) (x (k + 2))

theorem Psi_rec0 (b : List R) (m : Nat) :
    CgWindow.Psi K b 1 (m + 1) = K.add (CgWindow.Psi K b 0 m) (CgWindow.Psi K b 0 (m + 2)) := by
  have e1 : CgWindow.Psi K b 1 (m + 1) = Window.P K (co K b) m 2 := by
    have := CgWindow.Psi_lo K b 1 m; rw [Nat.add_comm 1 m] at this; exact this
  have e2 : CgWindow.Psi K b 0 m = Window.P K (co K b) m 1 := by
    have := CgWindow.Psi_lo K b 0 m; rw [Nat.zero_add] at this; exact this
  have e3 : CgWindow.Psi K b 0 (m + 2) = Window.P K (co K b) (m + 2) 1 := by
    have := CgWindow.Psi_lo K b 0 (m + 2); rw [Nat.zero_add] at this; exact this
  have p1 : ∀ c, Window.P K (co K b) c 1 = co K b c := fun c => by
    show K.add K.zero (co K b (c + 2 * 0)) = _; rw [Nat.mul_zero, Nat.add_zero]; lib_ring
  rw [e1, e2, e3, Window.P_shift K _ m 1, p1, p1]

/-- **χ₁ moves between the factors** (sum form) -/
theorem chi1_sum (b : List R) (x : Nat → R) (M m : Nat) (hz1 : x (M + 1) = K.zero) (hz2 : x (M + 2) = K.zero) :
    sumN K (fun k => K.mul (chi1f K x k) (CgWindow.Psi K b k (m + 1))) (M + 2)
      = sumN K (fun j => K.mul (x j) (K.add (CgWindow.Psi K b j m) (CgWindow.Psi K b j (m + 2)))) (M + 1) := by
  -- Ψ' k = Ψ_{m+1}(k)
  have hrec : ∀ j, K.add (CgWindow.Psi K b (j + 1) m) (CgWindow.Psi K b (j + 1) (m + 2))
      = K.add (CgWindow.Psi K b (j + 2) (m + 1)) (CgWindow.Psi K b j (m + 1)) := fun j => (Psi_rec K b j m).symm
  rw [sumN_shift K _ (M + 1), sumN_shift K (fun j => K.mul (x j) (K.add (CgWindow.Psi K b j m) (CgWindow.Psi K b j (m + 2)))) M]
  show K.add (K.mul (x 1) (CgWindow.Psi K b 0 (m + 1)))
      (sumN K (fun k => K.mul (K.add (x k) (x (k + 2))) (CgWindow.Psi K b (k + 1) (m + 1))) (M + 1)) = _
  rw [sumN_ext K _ (fun k => K.add (K.mul (x k) (CgWindow.Psi K b (k + 1) (m + 1))) (K.mul (x (k + 2)) (CgWindow.Psi K b (k + 1) (m + 1))))
      (fun k => by lib_ring) (M + 1), sumN_add, sumN_shift K (fun k => K.mul (x k) (CgWindow.Psi K b (k + 1) (m + 1))) M]
  rw [sumN_ext K (fun k => K.mul (x (k + 1)) (K.add (CgWindow.Psi K b (k + 1) m) (CgWindow.Psi K b (k + 1) (m + 2))))
      (fun k => K.add (K.mul (x (k + 1)) (CgWindow.Psi K b (k + 2) (m + 1))) (K.mul (x (k + 1)) (CgWindow.Psi K b k (m + 1))))
      (fun k => by rw [hrec]; lib_ring) M, sumN_add, ← Psi_rec0]
  -- remaining: x_1 Ψ'(0) + Σ_{k<M+1} x_{k+2} Ψ'(k+1) = Σ_{j<M} x_{j+1} Ψ'(j)  (up to the common terms)
  have key : K.add (K.mul (x 1) (CgWindow.Psi K b 0 (m + 1))) (sumN K (fun k => K.mul (x (k + 2)) (CgWindow.Psi K b (k + 1) (m + 1))) (M + 1))
      = sumN K (fun k => K.mul (x (k + 1)) (CgWindow.Psi K b k (m + 1))) M := by
    cases M with
    | zero =>
      show K.add (K.mul (x 1) _) (K.add K.zero (K.mul (x (0 + 2)) _)) = K.zero
      rw [show (0 : Nat) + 2 = 2 from rfl, show x 1 = x (0 + 1) from rfl, hz1, hz2]; lib_ring
    | succ M' =>
      rw [sumN_shift K (fun k => K.mul (x (k + 1)) (CgWindow.Psi K b k (m + 1))) M']
      show K.add _ (K.add (K.add (sumN K (fun k => K.mul (x (k + 2)) (CgWindow.Psi K b (k + 1) (m + 1))) M')
          (K.mul (x (M' + 2)) (CgWindow.Psi K b (M' + 1) (m + 1)))) (K.mul (x (M' + 1 + 2)) (CgWindow.Psi K b (M' + 1 + 1) (m + 1))))
        = K.add (K.mul (x 1) (CgWindow.Psi K b 0 (m + 1))) (sumN K (fun k => K.mul (x (k + 2)) (CgWindow.Psi K b (k + 1) (m + 1))) M')
      rw [show M' + 2 = M' + 1 + 1 from rfl, hz1, show M' + 1 + 2 = M' + 1 + 2 from rfl, hz2]
      lib_ring
  rw [← key]
  have eS : sumN K (fun k => K.mul (x (k + 1)) (CgWindow.Psi K b (k + 1 + 1) (m + 1))) M
      = sumN K (fun k => K.mul (x (k + 1)) (CgWindow.Psi K b (k + 2) (m + 1))) M := rfl
  rw [eS, show (0 : Nat) + 1 = 1 from rfl]
  lib_ring

/-- **general one-factor step** (weights y over M+1 rows, fixed v-good factor B, M ≤ n + |B|) -/
theorem one_step_gen (F : OField.OF K O) (B : List R) (hBg : Good K O B) (M n : Nat) (hM : M ≤ n + B.length)
    (y g : Nat → R) (hy : ∀ k, O.le K.zero (y k)) (hg : ∀ m, O.le (g (m + 1)) (g m)) (hg0 : ∀ m, O.le K.zero (g m)) :
    O.le (K.mul (sumN K (fun k => K.mul (K.mul (y k) (CgWindow.Psi K B k (n + 1))) (g k)) (M + 1))
        (sumN K (fun k => K.mul (y k) (CgWindow.Psi K B k n)) (M + 1)))
      (K.mul (sumN K (fun k => K.mul (K.mul (y k) (CgWindow.Psi K B k n)) (g k)) (M + 1))
        (sumN K (fun k => K.mul (y k) (CgWindow.Psi K B k (n + 1))) (M + 1))) := by
  have ⟨hb, hpos, hv, h0⟩ := hBg
  let Pm := fun m => CgWindow.Psi K B m n
  let Qm := fun m => CgWindow.Psi K B m (n + 1)
  have hP : ∀ m, O.le K.zero (Pm m) := fun m => OneStep.Psi_nn' K O B hb m n
  have hQ : ∀ m, O.le K.zero (Qm m) := fun m => OneStep.Psi_nn' K O B hb m (n + 1)
  have hc : ∀ m, O.le (K.mul (Qm m) (Pm (m + 1))) (K.mul (Qm (m + 1)) (Pm m)) := fun m => by
    have d := OneStep.det_nn_t K O F B hb hpos hv h0 m n
    have d' : O.le K.zero (K.add (K.mul (Qm (m + 1)) (Pm m)) (K.neg (K.mul (Qm m) (Pm (m + 1))))) := d
    have := O.add_le_add _ _ _ _ d' (O.le_refl (K.mul (Qm m) (Pm (m + 1))))
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ ?_)) <;> lib_ring
  have nonz : ∀ m, m < M → (∀ e, n = m + e → e < B.length) → Pm m ≠ K.zero := by
    intro m hm hst
    cases Nat.lt_or_ge n m with
    | inl hl =>
      have ⟨d, hd⟩ := L1Zero.ex_add n m (Nat.le_of_lt hl)
      have g1 := (Psi_ge K O B hb m n).2 (Nat.le_of_lt hl) d hd
      have hdl : d < B.length := by
        have : n + d < n + B.length := by rw [← hd]; exact Nat.lt_of_lt_of_le hm hM
        exact Nat.lt_of_add_lt_add_left this
      exact ne_of_ge K O _ _ (hb d) g1 (hpos d hdl)
    | inr hg' =>
      have ⟨e, he⟩ := L1Zero.ex_add m n hg'
      have g1 := (Psi_ge K O B hb m n).1 hg' e he
      exact ne_of_ge K O _ _ (hb e) g1 (hpos e (hst e he))
  have zer : ∀ m e, B.length ≤ e → CgWindow.Psi K B m (m + e) = K.zero := by
    intro m e h
    rw [CgWindow.Psi_lo]; exact P_zero_far K B e h (m + 1)
  have nz : ∃ s, (∀ m, m < s → Pm m = K.zero ∧ Qm m = K.zero) ∧ (∀ m, s ≤ m → m < M → Pm m ≠ K.zero) := by
    cases Nat.lt_or_ge n B.length with
    | inl hl =>
      refine ⟨0, fun m h => absurd h (Nat.not_lt_zero _), fun m _ hm => nonz m hm (fun e he => ?_)⟩
      exact Nat.lt_of_le_of_lt (by rw [he]; exact Nat.le_add_left e m) hl
    | inr hg' =>
      have ⟨t, ht⟩ := L1Zero.ex_add B.length n hg'
      refine ⟨t + 1, fun m hm => ?_, fun m hs hm => nonz m hm (fun e he => ?_)⟩
      · have ⟨u, hu⟩ := L1Zero.ex_add m t (Nat.le_of_lt_succ hm)
        have e1 : n = m + (B.length + u) := by rw [ht, hu]; lib_nat
        have e2 : n + 1 = m + (B.length + u + 1) := by rw [e1]; lib_nat
        refine ⟨?_, ?_⟩
        · show CgWindow.Psi K B m n = K.zero
          rw [e1]; exact zer m _ (Nat.le_add_right _ _)
        · show CgWindow.Psi K B m (n + 1) = K.zero
          rw [e2]; exact zer m _ (Nat.le_trans (Nat.le_add_right _ u) (Nat.le_succ _))
      · have ⟨v, hv'⟩ := L1Zero.ex_add (t + 1) m hs
        have q : t + (v + e + 1) = t + B.length := by
          rw [show t + (v + e + 1) = (t + 1 + v) + e by lib_nat, ← hv', ← he, ht]; lib_nat
        have q2 := cancel_add t _ _ q
        rw [← q2]; exact Nat.lt_succ_of_le (Nat.le_add_left e v)
  have ⟨s, hz, hne⟩ := nz
  have pw := pairwise K O F Pm Qm hP hQ s M hz hne hc
  exact OneFactor.one_factor_pw K O (fun k => K.mul (y k) (Qm k)) (fun k => K.mul (y k) (Pm k)) g (M + 1)
    (fun i j hij hj => by
      have ⟨k, e⟩ := L1Zero.ex_add i j (Nat.le_of_lt hij)
      have t := pw i k (by rw [← e]; exact Nat.le_of_lt_succ hj)
      rw [← e] at t
      have u := O.mul_le_mul_right _ _ _ t (O.mul_nonneg _ _ (hy i) (hy j))
      refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ u (TripleE.le_of_eq' K O _ _ ?_)) <;> lib_ring)
    hg hg0

/-- **bond moving keeps v-monotonicity** (levels m ≥ 0 of VV for c = X·X, i.e. c ≼ χ₁c at n = m + 1) -/
theorem prod_VV (F : OField.OF K O) (X : List R) (hXg : Good K O X) (M : Nat) (hX : X.length = M + 2) (m : Nat) :
    O.le (K.mul (K.add (cgc K X X m) (cgc K X X (m + 2))) (cgc K X X (m + 2)))
      (K.mul (K.add (cgc K X X (m + 1)) (cgc K X X (m + 3))) (cgc K X X (m + 1))) := by
  have ⟨hb, hpos, hv, h0⟩ := hXg
  let x := co K X
  let y := chi1f K x
  have hz : ∀ j, M + 2 ≤ j → x j = K.zero := fun j h => HeatLR.co_out K X j (by rw [hX]; exact h)
  have hxp : ∀ j, j < M + 2 → x j ≠ K.zero := fun j h => hpos j (by rw [hX]; exact h)
  have hy : ∀ k, O.le K.zero (y k) := fun k => by
    cases k with
    | zero => exact hb 1
    | succ k => have := O.add_le_add _ _ _ _ (hb k) (hb (k + 2)); rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this
  have hyne : ∀ k, k ≤ M + 2 → y k ≠ K.zero := fun k hk => by
    cases k with
    | zero => exact hxp 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _))
    | succ k =>
      intro e
      have lo := HeatV.le_add_nn K O (x k) (x (k + 2)) (hb (k + 2))
      have : y (k + 1) = K.add (x k) (x (k + 2)) := rfl
      rw [← this, e] at lo
      exact hxp k (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk) (O.le_antisymm _ _ lo (hb k))
  let g := fun k => K.mul (x k) (F.inv (y k))
  have hg0 : ∀ k, O.le K.zero (g k) := fun k => by
    cases Nat.lt_or_ge k (M + 3) with
    | inl h => exact O.mul_nonneg _ _ (hb k) (F.inv_pos _ (hy k) (hyne k (Nat.le_of_lt_succ h)))
    | inr h => show O.le K.zero (K.mul (x k) _); rw [hz k (Nat.le_trans (Nat.le_succ _) h)]; rw [K.mul_comm, DetChain.mul_zero]; exact O.le_refl _
  have gy : ∀ k, k ≤ M + 2 → K.mul (y k) (g k) = x k := fun k hk => by
    show K.mul (y k) (K.mul (x k) (F.inv (y k))) = x k
    rw [show K.mul (y k) (K.mul (x k) (F.inv (y k))) = K.mul (x k) (K.mul (y k) (F.inv (y k))) by lib_ring, F.mul_inv _ (hyne k hk)]; lib_ring
  have hg : ∀ k, O.le (g (k + 1)) (g k) := fun k => by
    cases Nat.lt_or_ge (k + 1) (M + 2) with
    | inr h => show O.le (K.mul (x (k + 1)) _) _; rw [hz (k + 1) h, K.mul_comm, DetChain.mul_zero]; exact hg0 k
    | inl h =>
      -- cross form x_{k+1} y_k ≤ x_k y_{k+1}
      have cross : O.le (K.mul (x (k + 1)) (y k)) (K.mul (x k) (y (k + 1))) := by
        cases k with
        | zero => show O.le (K.mul (x 1) (x 1)) (K.mul (x 0) (K.add (x 0) (x 2))); rw [K.mul_comm (x 0)]; exact h0
        | succ j =>
          have := hv j
          unfold HalfRatio.VV at this
          show O.le (K.mul (x (j + 2)) (K.add (x j) (x (j + 2)))) (K.mul (x (j + 1)) (K.add (x (j + 1)) (x (j + 3))))
          rw [K.mul_comm (x (j + 2)), K.mul_comm (x (j + 1))]; exact this
      have iy := F.inv_pos _ (hy k) (hyne k (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_lt h))))
      have iy1 := F.inv_pos _ (hy (k + 1)) (hyne (k + 1) (Nat.le_of_lt h))
      have t := O.mul_le_mul_right _ _ _ cross (O.mul_nonneg _ _ iy iy1)
      have e1 : K.mul (K.mul (x (k + 1)) (y k)) (K.mul (F.inv (y k)) (F.inv (y (k + 1)))) = g (k + 1) := by
        show _ = K.mul (x (k + 1)) (F.inv (y (k + 1)))
        rw [show K.mul (K.mul (x (k + 1)) (y k)) (K.mul (F.inv (y k)) (F.inv (y (k + 1))))
          = K.mul (K.mul (x (k + 1)) (F.inv (y (k + 1)))) (K.mul (y k) (F.inv (y k))) by lib_ring,
          F.mul_inv _ (hyne k (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_lt h))))]; lib_ring
      have e2 : K.mul (K.mul (x k) (y (k + 1))) (K.mul (F.inv (y k)) (F.inv (y (k + 1)))) = g k := by
        show _ = K.mul (x k) (F.inv (y k))
        rw [show K.mul (K.mul (x k) (y (k + 1))) (K.mul (F.inv (y k)) (F.inv (y (k + 1))))
          = K.mul (K.mul (x k) (F.inv (y k))) (K.mul (y (k + 1)) (F.inv (y (k + 1)))) by lib_ring,
          F.mul_inv _ (hyne (k + 1) (Nat.le_of_lt h))]; lib_ring
      rw [e1, e2] at t; exact t
  have os := one_step_gen K O F X hXg (M + 2) (m + 1) (by rw [hX]; exact Nat.le_add_left _ _) y g hy hg hg0
  have cg_eq : ∀ t, sumN K (fun k => K.mul (K.mul (y k) (CgWindow.Psi K X k t)) (g k)) (M + 3) = cgc K X X t := fun t => by
    rw [HalfRatio.sum_congr K _ (fun k => K.mul (x k) (CgWindow.Psi K X k t)) (M + 3) (fun k hk => by
      show K.mul (K.mul (y k) _) (g k) = _
      rw [show K.mul (K.mul (y k) (CgWindow.Psi K X k t)) (g k) = K.mul (K.mul (y k) (g k)) (CgWindow.Psi K X k t) by lib_ring,
        gy k (Nat.le_of_lt_succ hk)]),
      OneStep.cgc_sum K X X (M + 1) t hX]
    show K.add (sumN K (fun k => K.mul (co K X k) (CgWindow.Psi K X k t)) (M + 2)) (K.mul (co K X (M + 2)) (CgWindow.Psi K X (M + 2) t))
      = sumN K (fun j => K.mul (co K X j) (CgWindow.Psi K X j t)) (M + 2)
    rw [HeatLR.co_out K X (M + 2) (by rw [hX]; exact Nat.le_refl _)]; lib_ring
  have ch : ∀ t, sumN K (fun k => K.mul (y k) (CgWindow.Psi K X k (t + 1))) (M + 3) = K.add (cgc K X X t) (cgc K X X (t + 2)) := fun t => by
    have := chi1_sum K X x (M + 1) t (hz _ (Nat.le_refl _)) (hz _ (Nat.le_succ _))
    rw [this, sumN_ext K _ (fun j => K.add (K.mul (x j) (CgWindow.Psi K X j t)) (K.mul (x j) (CgWindow.Psi K X j (t + 2)))) (fun j => by lib_ring),
      sumN_add, OneStep.cgc_sum K X X (M + 1) t hX, OneStep.cgc_sum K X X (M + 1) (t + 2) hX]
  rw [cg_eq, cg_eq, ch m, ch (m + 1), show m + 1 + 1 = m + 2 from rfl, show m + 1 + 2 = m + 3 from rfl] at os
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ os (TripleE.le_of_eq' K O _ _ ?_)) <;> lib_ring

/-- **bond moving keeps v-monotonicity** (base condition c_1² ≤ (c_0 + c_2) c_0) -/
theorem prod_base (F : OField.OF K O) (X : List R) (hXg : Good K O X) (M : Nat) (hX : X.length = M + 2) :
    O.le (K.mul (cgc K X X 1) (cgc K X X 1)) (K.mul (K.add (cgc K X X 0) (cgc K X X 2)) (cgc K X X 0)) := by
  have ⟨hb, hpos, hv, h0⟩ := hXg
  let x := co K X
  let y := chi1f K x
  have hz : ∀ j, M + 2 ≤ j → x j = K.zero := fun j h => HeatLR.co_out K X j (by rw [hX]; exact h)
  have hxp : ∀ j, j < M + 2 → x j ≠ K.zero := fun j h => hpos j (by rw [hX]; exact h)
  have hy : ∀ k, O.le K.zero (y k) := fun k => by
    cases k with
    | zero => exact hb 1
    | succ k => have := O.add_le_add _ _ _ _ (hb k) (hb (k + 2)); rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this
  have hyne : ∀ k, k ≤ M + 2 → y k ≠ K.zero := fun k hk => by
    cases k with
    | zero => exact hxp 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _))
    | succ k =>
      intro e
      have lo := HeatV.le_add_nn K O (x k) (x (k + 2)) (hb (k + 2))
      have : y (k + 1) = K.add (x k) (x (k + 2)) := rfl
      rw [← this, e] at lo
      exact hxp k (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk) (O.le_antisymm _ _ lo (hb k))
  let g := fun k => K.mul (x k) (F.inv (y k))
  have hg0 : ∀ k, O.le K.zero (g k) := fun k => by
    cases Nat.lt_or_ge k (M + 3) with
    | inl h => exact O.mul_nonneg _ _ (hb k) (F.inv_pos _ (hy k) (hyne k (Nat.le_of_lt_succ h)))
    | inr h => show O.le K.zero (K.mul (x k) _); rw [hz k (Nat.le_trans (Nat.le_succ _) h)]; rw [K.mul_comm, DetChain.mul_zero]; exact O.le_refl _
  have gy : ∀ k, k ≤ M + 2 → K.mul (y k) (g k) = x k := fun k hk => by
    show K.mul (y k) (K.mul (x k) (F.inv (y k))) = x k
    rw [show K.mul (y k) (K.mul (x k) (F.inv (y k))) = K.mul (x k) (K.mul (y k) (F.inv (y k))) by lib_ring, F.mul_inv _ (hyne k hk)]; lib_ring
  have hg : ∀ k, O.le (g (k + 1)) (g k) := fun k => by
    cases Nat.lt_or_ge (k + 1) (M + 2) with
    | inr h => show O.le (K.mul (x (k + 1)) _) _; rw [hz (k + 1) h, K.mul_comm, DetChain.mul_zero]; exact hg0 k
    | inl h =>
      -- cross form x_{k+1} y_k ≤ x_k y_{k+1}
      have cross : O.le (K.mul (x (k + 1)) (y k)) (K.mul (x k) (y (k + 1))) := by
        cases k with
        | zero => show O.le (K.mul (x 1) (x 1)) (K.mul (x 0) (K.add (x 0) (x 2))); rw [K.mul_comm (x 0)]; exact h0
        | succ j =>
          have := hv j
          unfold HalfRatio.VV at this
          show O.le (K.mul (x (j + 2)) (K.add (x j) (x (j + 2)))) (K.mul (x (j + 1)) (K.add (x (j + 1)) (x (j + 3))))
          rw [K.mul_comm (x (j + 2)), K.mul_comm (x (j + 1))]; exact this
      have iy := F.inv_pos _ (hy k) (hyne k (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_lt h))))
      have iy1 := F.inv_pos _ (hy (k + 1)) (hyne (k + 1) (Nat.le_of_lt h))
      have t := O.mul_le_mul_right _ _ _ cross (O.mul_nonneg _ _ iy iy1)
      have e1 : K.mul (K.mul (x (k + 1)) (y k)) (K.mul (F.inv (y k)) (F.inv (y (k + 1)))) = g (k + 1) := by
        show _ = K.mul (x (k + 1)) (F.inv (y (k + 1)))
        rw [show K.mul (K.mul (x (k + 1)) (y k)) (K.mul (F.inv (y k)) (F.inv (y (k + 1))))
          = K.mul (K.mul (x (k + 1)) (F.inv (y (k + 1)))) (K.mul (y k) (F.inv (y k))) by lib_ring,
          F.mul_inv _ (hyne k (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_lt h))))]; lib_ring
      have e2 : K.mul (K.mul (x k) (y (k + 1))) (K.mul (F.inv (y k)) (F.inv (y (k + 1)))) = g k := by
        show _ = K.mul (x k) (F.inv (y k))
        rw [show K.mul (K.mul (x k) (y (k + 1))) (K.mul (F.inv (y k)) (F.inv (y (k + 1))))
          = K.mul (K.mul (x k) (F.inv (y k))) (K.mul (y (k + 1)) (F.inv (y (k + 1)))) by lib_ring,
          F.mul_inv _ (hyne (k + 1) (Nat.le_of_lt h))]; lib_ring
      rw [e1, e2] at t; exact t
  have os := one_step_gen K O F X hXg (M + 2) 0 (by rw [hX]; exact Nat.le_add_left _ _) y g hy hg hg0
  have cg_eq : ∀ t, sumN K (fun k => K.mul (K.mul (y k) (CgWindow.Psi K X k t)) (g k)) (M + 3) = cgc K X X t := fun t => by
    rw [HalfRatio.sum_congr K _ (fun k => K.mul (x k) (CgWindow.Psi K X k t)) (M + 3) (fun k hk => by
      show K.mul (K.mul (y k) _) (g k) = _
      rw [show K.mul (K.mul (y k) (CgWindow.Psi K X k t)) (g k) = K.mul (K.mul (y k) (g k)) (CgWindow.Psi K X k t) by lib_ring,
        gy k (Nat.le_of_lt_succ hk)]),
      OneStep.cgc_sum K X X (M + 1) t hX]
    show K.add (sumN K (fun k => K.mul (co K X k) (CgWindow.Psi K X k t)) (M + 2)) (K.mul (co K X (M + 2)) (CgWindow.Psi K X (M + 2) t))
      = sumN K (fun j => K.mul (co K X j) (CgWindow.Psi K X j t)) (M + 2)
    rw [HeatLR.co_out K X (M + 2) (by rw [hX]; exact Nat.le_refl _)]; lib_ring
  have ch1 : sumN K (fun k => K.mul (y k) (CgWindow.Psi K X k (0 + 1))) (M + 3) = K.add (cgc K X X 0) (cgc K X X 2) := by
    have := chi1_sum K X x (M + 1) 0 (hz _ (Nat.le_refl _)) (hz _ (Nat.le_succ _))
    rw [this, sumN_ext K _ (fun j => K.add (K.mul (x j) (CgWindow.Psi K X j 0)) (K.mul (x j) (CgWindow.Psi K X j (0 + 2)))) (fun j => by lib_ring),
      sumN_add, OneStep.cgc_sum K X X (M + 1) 0 hX, OneStep.cgc_sum K X X (M + 1) (0 + 2) hX]
  -- Ψ_0(k) = x_k and Ψ_1(j) = (χ₁x)_j
  have psi0 : ∀ k, CgWindow.Psi K X k 0 = x k := fun k => by
    have := CgWindow.Psi_hi K X 0 k; rw [Nat.zero_add] at this; rw [this]
    show K.add K.zero (co K X (k + 2 * 0)) = co K X k; rw [Nat.mul_zero, Nat.add_zero]; lib_ring
  have psi1 : ∀ j, CgWindow.Psi K X j 1 = y j := fun j => by
    cases j with
    | zero =>
      have := CgWindow.Psi_lo K X 0 1; rw [Nat.zero_add] at this; rw [this]
      show K.add K.zero (co K X (1 + 2 * 0)) = co K X 1; rw [Nat.mul_zero, Nat.add_zero]; lib_ring
    | succ j =>
      have := CgWindow.Psi_hi K X 1 j; rw [show 1 + j = j + 1 by lib_nat] at this; rw [this, Window.P_succ, Window.P_succ]
      show K.add (K.add K.zero (co K X (j + 2 * 0))) (co K X (j + 2 * 1)) = K.add (co K X j) (co K X (j + 2))
      rw [Nat.mul_zero, Nat.add_zero, Nat.mul_one]; lib_ring
  have c1 : sumN K (fun k => K.mul (y k) (CgWindow.Psi K X k 0)) (M + 3) = cgc K X X 1 := by
    rw [OneStep.cgc_sum K X X (M + 1) 1 hX, sumN_ext K _ (fun k => K.mul (x k) (y k)) (fun k => by rw [psi0]; lib_ring),
      sumN_ext K (fun j => K.mul (co K X j) (CgWindow.Psi K X j 1)) (fun k => K.mul (x k) (y k)) (fun k => by rw [psi1])]
    show K.add (sumN K (fun k => K.mul (co K X k) (y k)) (M + 2)) (K.mul (co K X (M + 2)) (y (M + 2))) = sumN K (fun k => K.mul (co K X k) (y k)) (M + 2)
    rw [HeatLR.co_out K X (M + 2) (by rw [hX]; exact Nat.le_refl _)]; lib_ring
  rw [cg_eq, cg_eq, ch1, c1, show (0 : Nat) + 1 = 1 from rfl] at os
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ os (TripleE.le_of_eq' K O _ _ ?_)) <;> lib_ring

theorem term_le_sum (f : Nat → R) (hf : ∀ j, O.le K.zero (f j)) : ∀ N j, j < N → O.le (f j) (sumN K f N)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | N + 1, j, h => by
    show O.le (f j) (K.add (sumN K f N) (f N))
    cases Nat.lt_or_ge j N with
    | inl hl => exact O.le_trans _ _ _ (term_le_sum f hf N j hl) (HeatV.le_add_nn K O _ _ (hf N))
    | inr hg =>
      have e : j = N := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rw [e]; have := O.add_le_add _ _ _ _ (OneFactor.sum_nn K O f hf N) (O.le_refl (f N))
      rw [show K.add K.zero (f N) = f N by lib_ring] at this; exact this

/-- the exact (untruncated) product as a list: [c_0, …, c_{2M+2}] for X of length M + 2 -/
def prodL (X : List R) (M : Nat) : List R := ListRow.listF (fun t => cgc K X X t) 0 (2 * M + 3)

theorem cgc_far (X : List R) (M : Nat) (hX : X.length = M + 2) (n : Nat) (hn : 2 * M + 3 ≤ n) : cgc K X X n = K.zero := by
  rw [OneStep.cgc_sum K X X (M + 1) n hX]
  have : ∀ j, j < M + 2 → CgWindow.Psi K X j n = K.zero := fun j hj => by
    have ⟨e, he⟩ := L1Zero.ex_add j n (Nat.le_trans (Nat.le_of_lt (Nat.lt_of_lt_of_le hj (by
      rw [show 2 * M + 3 = (M + 2) + (M + 1) by lib_nat]; exact Nat.le_add_right _ _))) hn)
    subst he
    rw [CgWindow.Psi_lo]
    apply P_zero_far K X e
    rw [hX]
    have h1 : j + (M + 2) ≤ j + e := Nat.le_trans (by
      rw [show 2 * M + 3 = (M + 1) + (M + 2) by lib_nat]
      exact Nat.add_le_add_right (Nat.le_of_lt_succ hj) _) hn
    exact cancel_le j _ _ h1
  rw [HalfRatio.sum_congr K _ (fun _ => K.zero) (M + 2) (fun j hj => by rw [this j hj]; lib_ring)]
  exact CgWindow.sum_co_nil K (fun _ => 0) (M + 2) |> fun _ => by
    have : ∀ N, sumN K (fun _ => (K.zero : R)) N = K.zero := by
      intro N; induction N with
      | zero => rfl
      | succ N ih => show K.add _ K.zero = K.zero; rw [ih]; lib_ring
    exact this _

theorem co_prodL (X : List R) (M : Nat) (hX : X.length = M + 2) (j : Nat) : co K (prodL K X M) j = cgc K X X j := by
  cases Nat.lt_or_ge j (2 * M + 3) with
  | inl h => unfold prodL; rw [ListRow.co_listF K _ _ 0 j h, Nat.zero_add]
  | inr h =>
    rw [cgc_far K X M hX j h]
    exact HeatLR.co_out K _ j (by unfold prodL; rw [OneStep.len_listF]; exact h)

/-- **the bond-moving product of a v-good list is v-good** -/
theorem Good_prod (X : List R) (hXg : Good K O X) (M : Nat) (hX : X.length = M + 2) (F : OField.OF K O) :
    Good K O (prodL K X M) := by
  have ⟨hb, hpos, _, _⟩ := hXg
  have nn : ∀ t, O.le K.zero (cgc K X X t) := fun t => by
    rw [OneStep.cgc_sum K X X (M + 1) t hX]
    exact OneFactor.sum_nn K O _ (fun j => O.mul_nonneg _ _ (hb j) (OneStep.Psi_nn' K O X hb j t)) _
  refine ⟨fun j => by rw [co_prodL K X M hX]; exact nn j, ?_, fun m => ?_, ?_⟩
  · intro j hj
    rw [co_prodL K X M hX]
    have hj' : j < 2 * M + 3 := by unfold prodL at hj; rw [OneStep.len_listF] at hj; exact hj
    cases Nat.lt_or_ge j (M + 2) with
    | inl hl =>
      have lo := cgc_ge K O X X (M + 1) hX hb hb j
      exact ne_of_ge K O _ _ (O.mul_nonneg _ _ (hb 0) (hb j)) lo (fun z =>
        hpos j (by rw [hX]; exact hl) (O.pos_mul_eq_zero _ _ (hb 0) (hpos 0 (by rw [hX]; exact Nat.zero_lt_succ _)) z))
    | inr hg =>
      have ⟨d, hd⟩ := L1Zero.ex_add (M + 1) j (Nat.le_trans (Nat.le_succ _) hg)
      have hdl : d < M + 2 := by
        have : M + 1 + d < M + 1 + (M + 2) := by rw [← hd, show M + 1 + (M + 2) = 2 * M + 3 by lib_nat]; exact hj'
        exact Nat.lt_of_add_lt_add_left this
      have t1 := term_le_sum K O (fun k => K.mul (co K X k) (CgWindow.Psi K X k j))
        (fun k => O.mul_nonneg _ _ (hb k) (OneStep.Psi_nn' K O X hb k j)) (M + 2) (M + 1) (Nat.lt_succ_self _)
      rw [← OneStep.cgc_sum K X X (M + 1) j hX] at t1
      have t2 := (Psi_ge K O X hb (M + 1) j).1 (Nat.le_trans (Nat.le_succ _) hg) d hd
      have t3 := O.mul_le_mul_right _ _ _ t2 (hb (M + 1))
      have lo : O.le (K.mul (co K X d) (co K X (M + 1))) (cgc K X X j) := by
        refine O.le_trans _ _ _ t3 (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) t1); lib_ring
      exact ne_of_ge K O _ _ (O.mul_nonneg _ _ (hb d) (hb (M + 1))) lo (fun z =>
        hpos d (by rw [hX]; exact hdl) (O.pos_mul_eq_zero _ _ (hb (M + 1)) (hpos (M + 1) (by rw [hX]; exact Nat.lt_succ_self _))
          (by rw [K.mul_comm]; exact z)))
  · unfold HalfRatio.VV
    rw [co_prodL K X M hX, co_prodL K X M hX, co_prodL K X M hX, co_prodL K X M hX]
    exact prod_VV K O F X hXg M hX m
  · rw [co_prodL K X M hX, co_prodL K X M hX, co_prodL K X M hX]
    exact prod_base K O F X hXg M hX

end L1Full

#print axioms L1Full.pairwise
#print axioms L1Full.P_ge_first
#print axioms L1Full.P_zero_far
#print axioms L1Full.one_step_eq
#print axioms L1Full.cg_comm
#print axioms L1Full.cgc_comm
#print axioms L1Full.l1
#print axioms L1Full.l1_in
#print axioms L1Full.Psi_rec
#print axioms L1Full.Psi_rec0
#print axioms L1Full.chi1_sum
#print axioms L1Full.one_step_gen
#print axioms L1Full.prod_VV
#print axioms L1Full.prod_base
#print axioms L1Full.cgc_far
#print axioms L1Full.Good_prod
#print axioms L1Full.cancel_add
#print axioms L1Full.cancel_le
#print axioms L1Full.Psi_ge
#print axioms L1Full.ne_of_ge
#print axioms L1Full.dist_symm
#print axioms L1Full.cancel_add_r
#print axioms L1Full.cgc_ge
#print axioms L1Full.term_le_sum
#print axioms L1Full.co_prodL
