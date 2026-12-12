/-
  ym/OneStep — T45, G44-L1 assembly: one bond-moving factor at a time. For a fixed factor B = listF Z 0 N cut from an
  infinite v-monotone positive Z, and lists X, Y of length L with X_k = Y_k g_k (g nonincreasing ≥ 0), at every level n
  with L + n + 6 ≤ N:   (X·B)_{n+1} (Y·B)_n ≤ (X·B)_n (Y·B)_{n+1}   (X·B ≼_LR Y·B).
  Lean 4 core only, no axioms.
-/
import ym.ListRow
import ym.TripleA
import ym.HeatLR

namespace OneStep

open YMChain LinkIntegral SU2Char QBinom HeatPair MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem P_ne (f : Nat → R) (hf : ∀ j, O.le K.zero (f j)) (c l : Nat) (h : f (c + 2 * l) ≠ K.zero) :
    Window.P K f c (l + 1) ≠ K.zero := by
  intro e
  have lo : O.le (f (c + 2 * l)) (Window.P K f c (l + 1)) := by
    rw [Window.P_succ]
    have := O.add_le_add _ _ _ _ (OneFactor.sum_nn K O (fun i => f (c + 2 * i)) (fun i => hf _) l) (O.le_refl (f (c + 2 * l)))
    rw [show K.add K.zero (f (c + 2 * l)) = f (c + 2 * l) by lib_ring] at this; exact this
  rw [e] at lo
  exact h (O.le_antisymm _ _ lo (hf _))

/-- CG row sums of the cut list are nonzero in range -/
theorem Psi_ne (Z : Nat → R) (hZ : ∀ j, O.le K.zero (Z j)) (hZne : ∀ j, Z j ≠ K.zero) (N j t : Nat) (h : j + t < N) :
    CgWindow.Psi K (ListRow.listF Z 0 N) j t ≠ K.zero := by
  have agree : ∀ i, i < N → co K (ListRow.listF Z 0 N) i = Z i := fun i hi => by rw [ListRow.co_listF K Z N 0 i hi, Nat.zero_add]
  have nn : ∀ i, O.le K.zero (co K (ListRow.listF Z 0 N) i) := by
    intro i
    cases Nat.lt_or_ge i N with
    | inl hi => rw [agree i hi]; exact hZ i
    | inr hi =>
      have : ∀ (l : List R) (k : Nat), l.length ≤ k → co K l k = K.zero := HeatLR.co_out K
      have len : ∀ M m, (ListRow.listF Z m M).length = M := by
        intro M; induction M with
        | zero => intro m; rfl
        | succ M ih => intro m; show (ListRow.listF Z (m + 1) M).length + 1 = M + 1; rw [ih]
      rw [this _ i (by rw [len]; exact hi)]; exact O.le_refl _
  cases Nat.lt_or_ge j t with
  | inl hl =>
    have ⟨e, he⟩ := L1Zero.ex_add j t (Nat.le_of_lt hl)
    subst he
    rw [CgWindow.Psi_lo]
    exact P_ne K O _ nn e j (by rw [agree _ (by rw [show e + 2 * j = j + (j + e) by lib_nat]; exact h)]; exact hZne _)
  | inr hg =>
    have ⟨d, hd⟩ := L1Zero.ex_add t j hg
    subst hd
    rw [CgWindow.Psi_hi]
    exact P_ne K O _ nn d t (by rw [agree _ (by rw [show d + 2 * t = t + d + t by lib_nat]; exact h)]; exact hZne _)

theorem len_listF (Z : Nat → R) : ∀ M m, (ListRow.listF Z m M).length = M
  | 0, _ => rfl
  | M + 1, m => by show (ListRow.listF Z (m + 1) M).length + 1 = M + 1; rw [len_listF Z M (m + 1)]

theorem co_nn (Z : Nat → R) (hZ : ∀ j, O.le K.zero (Z j)) (N i : Nat) : O.le K.zero (co K (ListRow.listF Z 0 N) i) := by
  cases Nat.lt_or_ge i N with
  | inl hi => rw [ListRow.co_listF K Z N 0 i hi, Nat.zero_add]; exact hZ i
  | inr hi => rw [HeatLR.co_out K _ i (by rw [len_listF]; exact hi)]; exact O.le_refl _

theorem Psi_nn (Z : Nat → R) (hZ : ∀ j, O.le K.zero (Z j)) (N j t : Nat) :
    O.le K.zero (CgWindow.Psi K (ListRow.listF Z 0 N) j t) := by
  cases Nat.lt_or_ge j t with
  | inl hl =>
    have ⟨e, he⟩ := L1Zero.ex_add j t (Nat.le_of_lt hl)
    subst he; rw [CgWindow.Psi_lo]; exact OneFactor.sum_nn K O _ (fun i => co_nn K O Z hZ N _) _
  | inr hg =>
    have ⟨d, hd⟩ := L1Zero.ex_add t j hg
    subst hd; rw [CgWindow.Psi_hi]; exact OneFactor.sum_nn K O _ (fun i => co_nn K O Z hZ N _) _

theorem cgc_sum (a b : List R) (M t : Nat) (ha : a.length = M + 1) :
    cgc K a b t = sumN K (fun j => K.mul (co K a j) (CgWindow.Psi K b j t)) (M + 1) := by
  show dot K 0 a (fun j => CgWindow.Psi K b j t) = _
  rw [TripleA.dot_sumN, ha]
  exact sumN_ext K _ _ (fun j => by rw [Nat.zero_add]) _

/-- **one bond-moving factor**: X·B ≼_LR Y·B at level n -/
theorem one_step (F : OField.OF K O) (Z : Nat → R) (hZ : ∀ j, O.le K.zero (Z j)) (hZne : ∀ j, Z j ≠ K.zero)
    (hv : ∀ m, HalfRatio.VV K O Z m) (h0 : O.le (K.mul (Z 1) (Z 1)) (K.mul (K.add (Z 0) (Z 2)) (Z 0)))
    (N M n : Nat) (hN : M + 1 + n + 6 ≤ N) (Xl Yl : List R) (hX : Xl.length = M + 1) (hYl : Yl.length = M + 1)
    (g : Nat → R) (hg : ∀ m, O.le (g (m + 1)) (g m)) (hg0 : ∀ m, O.le K.zero (g m))
    (hxy : ∀ k, co K Xl k = K.mul (co K Yl k) (g k)) (hy : ∀ k, O.le K.zero (co K Yl k))
    (hyne : ∀ k, k ≤ M → co K Yl k ≠ K.zero) :
    O.le (K.mul (cgc K Xl (ListRow.listF Z 0 N) (n + 1)) (cgc K Yl (ListRow.listF Z 0 N) n))
      (K.mul (cgc K Xl (ListRow.listF Z 0 N) n) (cgc K Yl (ListRow.listF Z 0 N) (n + 1))) := by
  -- notation
  have hP := fun j => Psi_nn K O Z hZ N j n
  have hQ := fun j => Psi_nn K O Z hZ N j (n + 1)
  let B := ListRow.listF Z 0 N
  let y := fun k => co K Yl k
  let Pp := fun j => CgWindow.Psi K B j n
  let Qq := fun j => CgWindow.Psi K B j (n + 1)
  let r := fun j => cond (HalfRatio.ltb j (M + 1)) (K.mul (y j) (Qq j)) (K.mul (y M) (Qq M))
  let p := fun j => cond (HalfRatio.ltb j (M + 1)) (K.mul (y j) (Pp j)) (K.mul (y M) (Pp M))
  have rlt : ∀ j, j < M + 1 → r j = K.mul (y j) (Qq j) := fun j h => by show cond _ _ _ = _; rw [HalfRatio.ltb_t j _ h]; rfl
  have plt : ∀ j, j < M + 1 → p j = K.mul (y j) (Pp j) := fun j h => by show cond _ _ _ = _; rw [HalfRatio.ltb_t j _ h]; rfl
  have rge : ∀ j, M + 1 ≤ j → r j = K.mul (y M) (Qq M) := fun j h => by show cond _ _ _ = _; rw [HalfRatio.ltb_f j _ h]; rfl
  have pge : ∀ j, M + 1 ≤ j → p j = K.mul (y M) (Pp M) := fun j h => by show cond _ _ _ = _; rw [HalfRatio.ltb_f j _ h]; rfl
  have pall : ∀ j, ∃ i, i ≤ M ∧ p j = K.mul (y i) (Pp i) := fun j => by
    cases Nat.lt_or_ge j (M + 1) with
    | inl h => exact ⟨j, Nat.le_of_lt_succ h, plt j h⟩
    | inr h => exact ⟨M, Nat.le_refl _, pge j h⟩
  have hp : ∀ j, O.le K.zero (p j) := fun j => by
    have ⟨i, _, e⟩ := pall j; rw [e]; exact O.mul_nonneg _ _ (hy i) (hP i)
  have hpne : ∀ j, p j ≠ K.zero := fun j => by
    have ⟨i, hi, e⟩ := pall j; rw [e]
    intro z
    exact Psi_ne K O Z hZ hZne N i n (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.add_le_add_right hi n))
      (Nat.le_trans (by rw [show M + 1 + n + 6 = (M + n + 1) + 6 by lib_nat]; exact Nat.le_add_right _ _) hN))
      (O.pos_mul_eq_zero _ _ (hy i) (hyne i hi) z)
  have hrp : ∀ j, O.le (K.mul (r j) (p (j + 1))) (K.mul (r (j + 1)) (p j)) := by
    intro j
    cases Nat.lt_or_ge (j + 1) (M + 1) with
    | inl h =>
      rw [rlt j (Nat.lt_trans (Nat.lt_succ_self j) h), plt (j + 1) h, rlt (j + 1) h, plt j (Nat.lt_trans (Nat.lt_succ_self j) h)]
      have d := ListRow.det_nn K O F Z hZ hZne hv h0 N j n (Nat.le_trans (by
        have : j + 1 ≤ M := Nat.le_of_lt_succ h
        rw [show M + 1 + n + 6 = M + n + 7 by lib_nat]
        exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_of_succ_le this) n) 6) (Nat.le_succ _)) hN)
      have d' : O.le K.zero (K.add (K.mul (Qq (j + 1)) (Pp j)) (K.neg (K.mul (Qq j) (Pp (j + 1))))) := d
      have t := O.mul_nonneg _ _ d' (O.mul_nonneg (y j) (y (j + 1)) (hy j) (hy (j + 1)))
      have u := HeatV.le_add_nn K O (K.mul (K.mul (y j) (Qq j)) (K.mul (y (j + 1)) (Pp (j + 1)))) _ t
      refine O.le_trans _ _ _ u (TripleE.le_of_eq' K O _ _ ?_)
      lib_ring
    | inr h =>
      rw [rge (j + 1) h, pge (j + 1) h]
      cases Nat.lt_or_ge j (M + 1) with
      | inl hj =>
        have e : j = M := Nat.le_antisymm (Nat.le_of_lt_succ hj) (Nat.le_of_succ_le_succ h)
        rw [rlt j hj, plt j hj, e]; exact O.le_refl _
      | inr hj => rw [rge j hj, pge j hj]; exact O.le_refl _
  have of := OneFactor.one_factor K O F r p g hp hpne hrp hg hg0 (M + 1)
  have er : ∀ (f : Nat → R), sumN K (fun k => K.mul (r k) (f k)) (M + 1) = sumN K (fun k => K.mul (K.mul (y k) (Qq k)) (f k)) (M + 1) :=
    fun f => HalfRatio.sum_congr K _ _ (M + 1) (fun k hk => by rw [rlt k hk])
  have ep : ∀ (f : Nat → R), sumN K (fun k => K.mul (p k) (f k)) (M + 1) = sumN K (fun k => K.mul (K.mul (y k) (Pp k)) (f k)) (M + 1) :=
    fun f => HalfRatio.sum_congr K _ _ (M + 1) (fun k hk => by rw [plt k hk])
  have er1 : sumN K r (M + 1) = sumN K (fun k => K.mul (y k) (Qq k)) (M + 1) := HalfRatio.sum_congr K _ _ (M + 1) (fun k hk => rlt k hk)
  have ep1 : sumN K p (M + 1) = sumN K (fun k => K.mul (y k) (Pp k)) (M + 1) := HalfRatio.sum_congr K _ _ (M + 1) (fun k hk => plt k hk)
  rw [er, ep, er1, ep1] at of
  rw [cgc_sum K Xl B M (n + 1) hX, cgc_sum K Yl B M n hYl, cgc_sum K Xl B M n hX, cgc_sum K Yl B M (n + 1) hYl]
  have ex : ∀ t, sumN K (fun j => K.mul (co K Xl j) (CgWindow.Psi K B j t)) (M + 1)
      = sumN K (fun k => K.mul (K.mul (y k) (CgWindow.Psi K B k t)) (g k)) (M + 1) :=
    fun t => sumN_ext K _ _ (fun k => by rw [hxy]; show _ = K.mul (K.mul (co K Yl k) _) (g k); lib_ring) _
  rw [ex, ex]
  exact of

/-- **row determinant ≥ 0 on any list whose coefficient function is v-monotone (truncated)** -/
theorem det_nn_t (F : OField.OF K O) (b : List R) (hb : ∀ j, O.le K.zero (co K b j))
    (hpos : ∀ j, j < b.length → co K b j ≠ K.zero) (hv : ∀ m, HalfRatio.VV K O (co K b) m)
    (h0 : O.le (K.mul (co K b 1) (co K b 1)) (K.mul (K.add (co K b 0) (co K b 2)) (co K b 0))) (k n : Nat) :
    O.le K.zero (ListRow.det K b k n) := by
  have hz : ∀ j, b.length ≤ j → co K b j = K.zero := fun j h => HeatLR.co_out K b j h
  have hp1 : ∀ j, j + 1 < b.length → co K b (j + 1) ≠ K.zero := fun j h => hpos (j + 1) h
  cases Nat.lt_or_ge k n with
  | inl hl =>
    have ⟨e, he⟩ := L1Zero.ex_add (k + 1) n hl
    subst he
    unfold ListRow.det
    rw [show k + 1 + e + 1 = k + e + 2 by lib_nat, show k + 1 + e = k + e + 1 by lib_nat, CgWindow.det_lo]
    exact Window.Del_nn_t K O F _ hb b.length hp1 hz hv e (k + 1)
  | inr hg =>
    cases Nat.lt_or_ge n k with
    | inl hl =>
      have ⟨d, hd⟩ := L1Zero.ex_add (n + 1) k hl
      subst hd
      unfold ListRow.det
      rw [show n + 1 + d + 1 = n + d + 2 by lib_nat, show n + 1 + d = n + d + 1 by lib_nat, CgWindow.det_hi]
      exact Window.Del_nn_t K O F _ hb b.length hp1 hz hv d (n + 1)
    | inr hg2 =>
      have e : k = n := Nat.le_antisymm hg2 hg
      subst e
      unfold ListRow.det
      rw [CgWindow.det_mid]
      have hZs : ∀ j, O.le K.zero (CgWindow.Zs K (co K b) j) := fun j => by cases j with
        | zero => exact O.le_refl _
        | succ j => exact hb j
      exact Window.Del_nn_t K O F (CgWindow.Zs K (co K b)) hZs (b.length + 1)
        (fun j h => hpos j (Nat.lt_of_succ_lt_succ h))
        (fun j h => by cases j with
          | zero => exact absurd h (Nat.not_succ_le_zero _)
          | succ j => exact hz j (Nat.le_of_succ_le_succ h))
        (CgWindow.VV_Zs K O (co K b) hv h0) 0 (k + 1)

theorem Psi_nn' (b : List R) (hb : ∀ j, O.le K.zero (co K b j)) (j t : Nat) : O.le K.zero (CgWindow.Psi K b j t) := by
  cases Nat.lt_or_ge j t with
  | inl hl =>
    have ⟨e, he⟩ := L1Zero.ex_add j t (Nat.le_of_lt hl)
    subst he; rw [CgWindow.Psi_lo]; exact OneFactor.sum_nn K O _ (fun i => hb _) _
  | inr hg =>
    have ⟨d, hd⟩ := L1Zero.ex_add t j hg
    subst hd; rw [CgWindow.Psi_hi]; exact OneFactor.sum_nn K O _ (fun i => hb _) _

end OneStep

#print axioms OneStep.P_ne
#print axioms OneStep.Psi_ne
#print axioms OneStep.cgc_sum
#print axioms OneStep.one_step
#print axioms OneStep.det_nn_t
