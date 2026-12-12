/-
  ym/L1Zero — T45, G44-L1 at n = 0: if X_j = Y_j g_j with g nonincreasing and ≥ 0, and the half-boundary ratios of Y
  satisfy t_m ≤ t_{Mx} (Y_{Mx+1} = 0), then u(X) ≤ u(Y) in cleared form:
    (2Σ_{j≤Mx} X_jX_{j+1})·Σ_{j≤Mx} Y_j² ≤ (Σ_{j≤Mx} X_j²)·N_{Mx}(Y),   N_{Mx}(Y) = 2Σ Y_jY_{j+1}.
  Proof: 2g_jg_{j+1} ≤ g_j² + g_{j+1}², reindexing, and Abel's inequality whose prefix sums are T·D_m − D·N_m ≥ 0.
  Lean 4 core only, no axioms.
-/
import ym.HalfRatio
import ym.AbelLR

namespace L1Zero

open YMChain LinkIntegral SU2Char QBinom HalfRatio

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem sum_le (f g : Nat → R) (h : ∀ j, O.le (f j) (g j)) : ∀ n, O.le (sumN K f n) (sumN K g n)
  | 0 => O.le_refl _
  | n + 1 => O.add_le_add _ _ _ _ (sum_le f g h n) (h n)

def pm (Y : Nat → R) : Nat → R
  | 0 => K.zero
  | j + 1 => K.mul (Y j) (Y (j + 1))

def cc (Y : Nat → R) (j : Nat) : R := K.add (K.mul (Y j) (Y (j + 1))) (pm K Y j)

theorem pre (Y : Nat → R) : ∀ m, sumN K (cc K Y) (m + 1) = Nn K Y m
  | 0 => by
    show K.add K.zero (K.add (K.mul (Y 0) (Y 1)) K.zero) = K.add (K.mul (two K) K.zero) (K.mul (Y 0) (Y 1))
    lib_ring
  | m + 1 => by
    show K.add (sumN K (cc K Y) (m + 1)) (K.add (K.mul (Y (m + 1)) (Y (m + 2))) (K.mul (Y m) (Y (m + 1)))) = Nn K Y (m + 1)
    rw [pre Y m, Nn_succ]; lib_ring

theorem reidx (Y G : Nat → R) : ∀ n,
    sumN K (fun j => K.mul (K.mul (Y j) (Y (j + 1))) (K.add (G j) (G (j + 1)))) n
      = K.add (sumN K (fun j => K.mul (cc K Y j) (G j)) n) (K.mul (pm K Y n) (G n))
  | 0 => by show K.zero = K.add K.zero (K.mul K.zero (G 0)); lib_ring
  | n + 1 => by
    show K.add (sumN K _ n) (K.mul (K.mul (Y n) (Y (n + 1))) (K.add (G n) (G (n + 1))))
      = K.add (K.add (sumN K (fun j => K.mul (cc K Y j) (G j)) n) (K.mul (K.add (K.mul (Y n) (Y (n + 1))) (pm K Y n)) (G n)))
          (K.mul (K.mul (Y n) (Y (n + 1))) (G (n + 1)))
    rw [reidx Y G n]; lib_ring

theorem sum_sub (f g : Nat → R) (a b : R) : ∀ n,
    sumN K (fun j => K.add (K.mul a (f j)) (K.neg (K.mul b (g j)))) n = K.add (K.mul a (sumN K f n)) (K.neg (K.mul b (sumN K g n)))
  | 0 => by show K.zero = K.add (K.mul a K.zero) (K.neg (K.mul b K.zero)); lib_ring
  | n + 1 => by
    show K.add (sumN K (fun j => K.add (K.mul a (f j)) (K.neg (K.mul b (g j)))) n) (K.add (K.mul a (f n)) (K.neg (K.mul b (g n))))
      = K.add (K.mul a (K.add (sumN K f n) (f n))) (K.neg (K.mul b (K.add (sumN K g n) (g n))))
    rw [sum_sub f g a b n]; lib_ring

/-- **L1 at n = 0 (abstract)** -/
theorem l1_zero (Y g : Nat → R) (hY : ∀ j, O.le K.zero (Y j)) (hg : ∀ m, O.le (g (m + 1)) (g m)) (hg0 : ∀ m, O.le K.zero (g m))
    (Mx : Nat) (hz : Y (Mx + 1) = K.zero)
    (hc : ∀ m, m ≤ Mx → O.le (K.mul (Nn K Y m) (Dd K Y Mx)) (K.mul (Nn K Y Mx) (Dd K Y m))) :
    O.le (K.mul (K.mul (two K) (sumN K (fun j => K.mul (K.mul (Y j) (g j)) (K.mul (Y (j + 1)) (g (j + 1)))) (Mx + 1))) (Dd K Y Mx))
      (K.mul (sumN K (fun j => K.mul (K.mul (Y j) (g j)) (K.mul (Y j) (g j))) (Mx + 1)) (Nn K Y Mx)) := by
  have hD := Dd_nn K O Y hY Mx
  have hG : ∀ m, O.le ((fun j => K.mul (g j) (g j)) (m + 1)) ((fun j => K.mul (g j) (g j)) m) := by
    intro m
    have s1 := O.mul_le_mul_right _ _ _ (hg m) (hg0 (m + 1))
    have s2 := O.mul_le_mul_right _ _ _ (hg m) (hg0 m)
    exact O.le_trans _ _ _ s1 (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (K.mul_comm _ _)) s2)
  have hG0 : ∀ m, O.le K.zero ((fun j => K.mul (g j) (g j)) m) := fun m => O.mul_nonneg _ _ (hg0 m) (hg0 m)
  -- step 1: AM-GM
  have s1 : O.le (K.mul (two K) (sumN K (fun j => K.mul (K.mul (Y j) (g j)) (K.mul (Y (j + 1)) (g (j + 1)))) (Mx + 1)))
      (sumN K (fun j => K.mul (K.mul (Y j) (Y (j + 1))) (K.add (K.mul (g j) (g j)) (K.mul (g (j + 1)) (g (j + 1))))) (Mx + 1)) := by
    rw [← sumN_mul]
    apply sum_le K O
    intro j
    have sq := O.mul_nonneg _ _ (O.mul_nonneg _ _ (hY j) (hY (j + 1)))
      (O.mul_nonneg (K.add (g j) (K.neg (g (j + 1)))) _ (HeatV.sub_nn K O _ _ (hg j)) (HeatV.sub_nn K O _ _ (hg j)))
    show O.le (K.mul (two K) (K.mul (K.mul (Y j) (g j)) (K.mul (Y (j + 1)) (g (j + 1)))))
      (K.mul (K.mul (Y j) (Y (j + 1))) (K.add (K.mul (g j) (g j)) (K.mul (g (j + 1)) (g (j + 1)))))
    refine O.le_trans _ _ _ (HeatV.le_add_nn K O _ _ sq) (TripleE.le_of_eq' K O _ _ ?_)
    unfold two; lib_ring
  have s1' := O.mul_le_mul_right _ _ _ s1 hD
  rw [reidx K Y (fun j => K.mul (g j) (g j)) (Mx + 1), show pm K Y (Mx + 1) = K.zero by
    show K.mul (Y Mx) (Y (Mx + 1)) = K.zero; rw [hz]; lib_ring] at s1'
  -- Abel with d_j = N·Y_j² − D·c_j
  have ab := AbelLR.abel K O (fun j => K.add (K.mul (Nn K Y Mx) (K.mul (Y j) (Y j))) (K.neg (K.mul (Dd K Y Mx) (cc K Y j))))
    (fun j => K.mul (g j) (g j)) hG hG0 (Mx + 1) (by
      intro m hm
      cases m with
      | zero => exact O.le_refl _
      | succ m' =>
        rw [sum_sub K (fun j => K.mul (Y j) (Y j)) (cc K Y) (Nn K Y Mx) (Dd K Y Mx) (m' + 1), pre]
        have h := hc m' (Nat.le_of_succ_le_succ hm)
        have e : K.mul (Dd K Y Mx) (Nn K Y m') = K.mul (Nn K Y m') (Dd K Y Mx) := K.mul_comm _ _
        have e2 : K.mul (Nn K Y Mx) (sumN K (fun j => K.mul (Y j) (Y j)) (m' + 1)) = K.mul (Nn K Y Mx) (Dd K Y m') := rfl
        rw [e, e2]
        exact HeatV.sub_nn K O _ _ h)
  have split : sumN K (fun j => K.mul (K.add (K.mul (Nn K Y Mx) (K.mul (Y j) (Y j))) (K.neg (K.mul (Dd K Y Mx) (cc K Y j)))) (K.mul (g j) (g j))) (Mx + 1)
      = K.add (K.mul (Nn K Y Mx) (sumN K (fun j => K.mul (K.mul (Y j) (Y j)) (K.mul (g j) (g j))) (Mx + 1)))
          (K.neg (K.mul (Dd K Y Mx) (sumN K (fun j => K.mul (cc K Y j) (K.mul (g j) (g j))) (Mx + 1)))) := by
    rw [← sum_sub]; exact sumN_ext K _ _ (fun j => by lib_ring) _
  rw [split] at ab
  have fin : O.le (K.mul (Dd K Y Mx) (sumN K (fun j => K.mul (cc K Y j) (K.mul (g j) (g j))) (Mx + 1)))
      (K.mul (Nn K Y Mx) (sumN K (fun j => K.mul (K.mul (Y j) (Y j)) (K.mul (g j) (g j))) (Mx + 1))) := by
    have t := O.add_le_add _ _ _ _ ab (O.le_refl (K.mul (Dd K Y Mx) (sumN K (fun j => K.mul (cc K Y j) (K.mul (g j) (g j))) (Mx + 1))))
    rw [show K.add K.zero (K.mul (Dd K Y Mx) (sumN K (fun j => K.mul (cc K Y j) (K.mul (g j) (g j))) (Mx + 1)))
      = K.mul (Dd K Y Mx) (sumN K (fun j => K.mul (cc K Y j) (K.mul (g j) (g j))) (Mx + 1)) by lib_ring] at t
    refine O.le_trans _ _ _ t (TripleE.le_of_eq' K O _ _ ?_); lib_ring
  have e3 : sumN K (fun j => K.mul (K.mul (Y j) (g j)) (K.mul (Y j) (g j))) (Mx + 1)
      = sumN K (fun j => K.mul (K.mul (Y j) (Y j)) (K.mul (g j) (g j))) (Mx + 1) := sumN_ext K _ _ (fun j => by lib_ring) _
  rw [e3]
  refine O.le_trans _ _ _ s1' (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ fin (TripleE.le_of_eq' K O _ _ ?_)))
  · lib_ring
  · lib_ring

theorem ex_add : ∀ m n : Nat, m ≤ n → ∃ d, n = m + d
  | 0, n, _ => ⟨n, (Nat.zero_add n).symm⟩
  | m + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | m + 1, n + 1, h => by
    have ⟨d, e⟩ := ex_add m n (Nat.le_of_succ_le_succ h)
    exact ⟨d, by rw [e]; lib_nat⟩

/-- **L1 at n = 0 for the truncated heat kernel**: X = Yt·g (g nonincreasing ≥ 0) has u(X) ≤ u(Yt) -/
theorem heat_l1_zero (F : OField.OF K O) (h1 : O.le K.zero K.one) (q : R) (hq0 : O.le K.zero q) (hq1 : O.le (pwR K q 2) K.one)
    (hYne : ∀ j, Yh K q j ≠ K.zero) (M : Nat)
    (hcut : O.le (K.mul (K.add (Yh K q M) (Yh K q (M + 2))) (Yh K q (M + 2))) (K.mul (Yh K q (M + 1)) (Yh K q (M + 1))))
    (g : Nat → R) (hg : ∀ m, O.le (g (m + 1)) (g m)) (hg0 : ∀ m, O.le K.zero (g m)) :
    O.le (K.mul (K.mul (two K) (sumN K (fun j => K.mul (K.mul (Yt K q (M + 3) j) (g j)) (K.mul (Yt K q (M + 3) (j + 1)) (g (j + 1)))) (M + 3)))
        (Dd K (Yt K q (M + 3)) (M + 2)))
      (K.mul (sumN K (fun j => K.mul (K.mul (Yt K q (M + 3) j) (g j)) (K.mul (Yt K q (M + 3) j) (g j))) (M + 3)) (Nn K (Yt K q (M + 3)) (M + 2))) :=
  l1_zero K O (Yt K q (M + 3)) g (Yt_nn K O h1 q hq0 (M + 3)) hg hg0 (M + 2) (Yt_ge K q (M + 3) (M + 3) (Nat.le_refl _))
    (fun m hm => by
      have ⟨d, e⟩ := ex_add m (M + 2) hm
      rw [e]; exact heat_trunc_chain K O F h1 q hq0 hq1 hYne M hcut m d)

/-- **L1 at n = 0 for any v-monotone weight** (route 6b: compare with the heat MK trajectory, which is v-monotone):
  Y ≥ 0, Y_j ≠ 0 for j ≤ Mx, Y_j = 0 for j > Mx, t_0 ≤ v_0, v_m ≤ v_{m+1} for m + 1 ≤ Mx; X = Y·g, g nonincreasing ⇒ u(X) ≤ u(Y). -/
theorem vv_l1_zero (F : OField.OF K O) (Y g : Nat → R) (hY : ∀ j, O.le K.zero (Y j)) (Mx : Nat)
    (hYne : ∀ j, j ≤ Mx → Y j ≠ K.zero) (hz : ∀ j, Mx < j → Y j = K.zero)
    (h0 : TV K O Y 0) (hv : ∀ m, m + 1 ≤ Mx → VV K O Y m)
    (hg : ∀ m, O.le (g (m + 1)) (g m)) (hg0 : ∀ m, O.le K.zero (g m)) :
    O.le (K.mul (K.mul (two K) (sumN K (fun j => K.mul (K.mul (Y j) (g j)) (K.mul (Y (j + 1)) (g (j + 1)))) (Mx + 1))) (Dd K Y Mx))
      (K.mul (sumN K (fun j => K.mul (K.mul (Y j) (g j)) (K.mul (Y j) (g j))) (Mx + 1)) (Nn K Y Mx)) := by
  have up := tv_upto K O F Y hY Mx hYne h0 hv
  have tv : ∀ m, TV K O Y m := by
    intro m
    cases Nat.lt_or_ge Mx (m + 1) with
    | inl hl =>
      unfold TV
      rw [hz (m + 1) hl]
      refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring : K.mul (Nn K Y m) K.zero = K.zero)) ?_
      have := O.add_le_add _ _ _ _ (hY m) (hY (m + 2))
      rw [show K.add K.zero K.zero = K.zero by lib_ring] at this
      exact O.mul_nonneg _ _ this (Dd_nn K O Y hY m)
    | inr hg' => exact up m (Nat.le_of_succ_le hg')
  have hY0 : Y 0 ≠ K.zero := hYne 0 (Nat.zero_le _)
  exact l1_zero K O Y g hY hg hg0 Mx (hz (Mx + 1) (Nat.lt_succ_self _))
    (fun m hm => by
      have ⟨d, e⟩ := ex_add m Mx hm
      rw [e]; exact t_chain K O F Y hY hY0 m (fun k _ => t_mono K O Y hY k (tv k)) d)

end L1Zero

#print axioms L1Zero.pre
#print axioms L1Zero.reidx
#print axioms L1Zero.l1_zero
#print axioms L1Zero.ex_add
#print axioms L1Zero.heat_l1_zero
#print axioms L1Zero.vv_l1_zero
