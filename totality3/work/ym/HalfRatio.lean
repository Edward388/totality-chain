/-
  ym/HalfRatio — T45, G44-L1 (n = 0 case, weighted-average induction). For Y : Nat → R positive put
    N_m = 2Σ_{j<m} Y_jY_{j+1} + Y_mY_{m+1},  D_m = Σ_{j≤m} Y_j²   (half-boundary ratio t_m = N_m/(2D_m)),
  v_m = (Y_m + Y_{m+2})/(2Y_{m+1}). If v is nondecreasing (V m) and t_0 ≤ v_0, then t_m ≤ v_m for all m and t is
  nondecreasing — t_{m+1} is a weighted average of t_m and v_m. Lean 4 core only, no axioms.
-/
import ym.HeatV
import ym.GridQ
import ym.Migdal

namespace HalfRatio

open YMChain LinkIntegral SU2Char QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def two : R := K.add K.one K.one

def Nn (Y : Nat → R) (m : Nat) : R :=
  K.add (K.mul (two K) (sumN K (fun j => K.mul (Y j) (Y (j + 1))) m)) (K.mul (Y m) (Y (m + 1)))

def Dd (Y : Nat → R) (m : Nat) : R := sumN K (fun j => K.mul (Y j) (Y j)) (m + 1)

/-- t_m ≤ v_m in cleared form -/
def TV (Y : Nat → R) (m : Nat) : Prop :=
  O.le (K.mul (Nn K Y m) (Y (m + 1))) (K.mul (K.add (Y m) (Y (m + 2))) (Dd K Y m))

/-- v_m ≤ v_{m+1} in cleared form -/
def VV (Y : Nat → R) (m : Nat) : Prop :=
  O.le (K.mul (K.add (Y m) (Y (m + 2))) (Y (m + 2))) (K.mul (K.add (Y (m + 1)) (Y (m + 3))) (Y (m + 1)))

theorem Nn_succ (Y : Nat → R) (m : Nat) :
    Nn K Y (m + 1) = K.add (Nn K Y m) (K.mul (Y (m + 1)) (K.add (Y m) (Y (m + 2)))) := by
  unfold Nn
  show K.add (K.mul (two K) (K.add (sumN K (fun j => K.mul (Y j) (Y (j + 1))) m) (K.mul (Y m) (Y (m + 1))))) (K.mul (Y (m + 1)) (Y (m + 2))) = _
  unfold two; lib_ring

theorem Dd_succ (Y : Nat → R) (m : Nat) : Dd K Y (m + 1) = K.add (Dd K Y m) (K.mul (Y (m + 1)) (Y (m + 1))) := rfl

/-- **induction step** -/
theorem tv_step (F : OField.OF K O) (Y : Nat → R) (hY : ∀ j, O.le K.zero (Y j)) (hYne : ∀ j, Y j ≠ K.zero) (m : Nat)
    (ih : TV K O Y m) (hv : VV K O Y m) : TV K O Y (m + 1) := by
  unfold TV at *; unfold VV at hv
  rw [Nn_succ, Dd_succ]
  show O.le (K.mul (K.add (Nn K Y m) (K.mul (Y (m + 1)) (K.add (Y m) (Y (m + 2))))) (Y (m + 2)))
    (K.mul (K.add (Y (m + 1)) (Y (m + 3))) (K.add (Dd K Y m) (K.mul (Y (m + 1)) (Y (m + 1)))))
  apply GridQ.cancel K O F (Y (m + 1)) _ _ (hY _) (hYne _)
  have hD : O.le K.zero (Dd K Y m) := by
    unfold Dd
    have : ∀ k, O.le K.zero (sumN K (fun j => K.mul (Y j) (Y j)) k) := by
      intro k; induction k with
      | zero => exact O.le_refl _
      | succ k ih => have := O.add_le_add _ _ _ _ ih (O.mul_nonneg _ _ (hY k) (hY k)); rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this
    exact this _
  have s1 := O.mul_le_mul_right _ _ _ ih (hY (m + 2))
  have s2 := O.mul_le_mul_right _ _ _ hv hD
  have s3 := O.mul_le_mul_right _ _ _ hv (O.mul_nonneg _ _ (hY (m + 1)) (hY (m + 1)))
  have s := O.add_le_add _ _ _ _ (O.le_trans _ _ _ s1 (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) s2)) s3
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s (TripleE.le_of_eq' K O _ _ ?_))
  · lib_ring
  · lib_ring

/-- t is nondecreasing where t ≤ v: N_m D_{m+1} ≤ N_{m+1} D_m -/
theorem t_mono (Y : Nat → R) (hY : ∀ j, O.le K.zero (Y j)) (m : Nat) (ih : TV K O Y m) :
    O.le (K.mul (Nn K Y m) (Dd K Y (m + 1))) (K.mul (Nn K Y (m + 1)) (Dd K Y m)) := by
  unfold TV at ih
  rw [Nn_succ, Dd_succ]
  have s := O.add_le_add _ _ _ _ (O.le_refl (K.mul (Nn K Y m) (Dd K Y m))) (O.mul_le_mul_right _ _ _ ih (hY (m + 1)))
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s (TripleE.le_of_eq' K O _ _ ?_))
  · lib_ring
  · lib_ring

/-- **all m**: base + v nondecreasing ⇒ t_m ≤ v_m -/
theorem tv_all (F : OField.OF K O) (Y : Nat → R) (hY : ∀ j, O.le K.zero (Y j)) (hYne : ∀ j, Y j ≠ K.zero)
    (h0 : TV K O Y 0) (hv : ∀ m, VV K O Y m) : ∀ m, TV K O Y m
  | 0 => h0
  | m + 1 => tv_step K O F Y hY hYne m (tv_all F Y hY hYne h0 hv m) (hv m)

/-- the heat kernel as a sequence -/
def Yh (q : R) (j : Nat) : R := K.mul (cN K (j + 1)) (pwR K q (j * (j + 2)))

theorem pq (q : R) (E a b k : Nat) (h : a + b = E + 2 * k) :
    K.mul (pwR K q a) (pwR K q b) = K.mul (pwR K q E) (pwR K (pwR K q 2) k) := by
  rw [← GKS.pwR_add, h, GKS.pwR_add, Migdal.pw_pw]

theorem ex1 (m : Nat) : m * (m + 2) + (m + 2) * (m + 4) = 2 * ((m + 1) * (m + 3)) + 2 * 1 := by lib_nat
theorem ex2 (m : Nat) : (m + 2) * (m + 4) + (m + 2) * (m + 4) = 2 * ((m + 1) * (m + 3)) + 2 * (2 * m + 5) := by lib_nat
theorem ex3 (m : Nat) : (m + 1) * (m + 3) + (m + 1) * (m + 3) = 2 * ((m + 1) * (m + 3)) + 2 * 0 := by lib_nat
theorem ex4 (m : Nat) : (m + 1) * (m + 3) + (m + 3) * (m + 5) = 2 * ((m + 1) * (m + 3)) + 2 * (2 * m + 6) := by lib_nat

/-- **heat kernel: v_m is nondecreasing** -/
theorem heat_VV (h1 : O.le K.zero K.one) (q : R) (hq0 : O.le K.zero q) (hq1 : O.le (pwR K q 2) K.one) (m : Nat) :
    VV K O (Yh K q) m := by
  unfold VV Yh
  show O.le (K.mul (K.add (K.mul (cN K (m + 1)) (pwR K q (m * (m + 2)))) (K.mul (cN K (m + 2 + 1)) (pwR K q ((m + 2) * (m + 2 + 2)))))
      (K.mul (cN K (m + 2 + 1)) (pwR K q ((m + 2) * (m + 2 + 2)))))
    (K.mul (K.add (K.mul (cN K (m + 1 + 1)) (pwR K q ((m + 1) * (m + 1 + 2)))) (K.mul (cN K (m + 3 + 1)) (pwR K q ((m + 3) * (m + 3 + 2)))))
      (K.mul (cN K (m + 1 + 1)) (pwR K q ((m + 1) * (m + 1 + 2)))))
  have hQ0 : O.le K.zero (pwR K q 2) := AreaLower.pw_nn K O q hq0 h1 2
  have I := HeatV.inner K O h1 (pwR K q 2) hQ0 hq1 m
  have s := O.mul_le_mul_right _ _ _ I (AreaLower.pw_nn K O q hq0 h1 (2 * ((m + 1) * (m + 3))))
  have p1 := pq K q (2 * ((m + 1) * (m + 3))) _ _ 1 (ex1 m)
  have p2 := pq K q (2 * ((m + 1) * (m + 3))) _ _ (2 * m + 5) (ex2 m)
  have p3 := pq K q (2 * ((m + 1) * (m + 3))) _ _ 0 (ex3 m)
  have p4 := pq K q (2 * ((m + 1) * (m + 3))) _ _ (2 * m + 6) (ex4 m)
  rw [show m + 2 + 1 = m + 3 from rfl, show m + 2 + 2 = m + 4 from rfl, show m + 1 + 1 = m + 2 from rfl,
    show m + 1 + 2 = m + 3 from rfl, show m + 3 + 1 = m + 4 from rfl, show m + 3 + 2 = m + 5 from rfl]
  have c1 := SU2CharExp.cN_mul K (m + 1) (m + 3)
  have c2 := SU2CharExp.cN_mul K (m + 3) (m + 3)
  have c3 := SU2CharExp.cN_mul K (m + 2) (m + 2)
  have c4 := SU2CharExp.cN_mul K (m + 2) (m + 4)
  have z0 : pwR K (pwR K q 2) 0 = K.one := rfl
  have z1 : pwR K (pwR K q 2) 1 = pwR K q 2 := by show K.mul K.one (pwR K q 2) = _; lib_ring
  have z6 : pwR K (pwR K q 2) (2 * m + 6) = K.mul (pwR K (pwR K q 2) (2 * m + 5)) (pwR K q 2) := rfl
  rw [z0] at p3; rw [z1] at p1; rw [z6] at p4
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s (TripleE.le_of_eq' K O _ _ ?_))
  · rw [c1, c2]
    have e : K.mul (K.add (K.mul (cN K (m + 1)) (pwR K q (m * (m + 2)))) (K.mul (cN K (m + 3)) (pwR K q ((m + 2) * (m + 4)))))
        (K.mul (cN K (m + 3)) (pwR K q ((m + 2) * (m + 4)))) =
        K.add (K.mul (K.mul (cN K (m + 1)) (cN K (m + 3))) (K.mul (pwR K q (m * (m + 2))) (pwR K q ((m + 2) * (m + 4)))))
          (K.mul (K.mul (cN K (m + 3)) (cN K (m + 3))) (K.mul (pwR K q ((m + 2) * (m + 4))) (pwR K q ((m + 2) * (m + 4))))) := by lib_ring
    rw [e, p1, p2]; lib_ring
  · rw [c3, c4]
    have e : K.mul (K.add (K.mul (cN K (m + 2)) (pwR K q ((m + 1) * (m + 3)))) (K.mul (cN K (m + 4)) (pwR K q ((m + 3) * (m + 5)))))
        (K.mul (cN K (m + 2)) (pwR K q ((m + 1) * (m + 3)))) =
        K.add (K.mul (K.mul (cN K (m + 2)) (cN K (m + 2))) (K.mul (pwR K q ((m + 1) * (m + 3))) (pwR K q ((m + 1) * (m + 3)))))
          (K.mul (K.mul (cN K (m + 2)) (cN K (m + 4))) (K.mul (pwR K q ((m + 1) * (m + 3))) (pwR K q ((m + 3) * (m + 5))))) := by lib_ring
    rw [e, p3, p4]; lib_ring

/-- base case t_0 ≤ v_0 for the heat kernel: 4Q³ ≤ 1 + 3Q⁴ = 4Q³ + (1−Q)²(1+2Q+3Q²) -/
theorem heat_TV0 (h1 : O.le K.zero K.one) (q : R) (hq0 : O.le K.zero q) : TV K O (Yh K q) 0 := by
  unfold TV Nn Dd Yh
  have hQ0 : O.le K.zero (pwR K q 2) := AreaLower.pw_nn K O q hq0 h1 2
  have e6 : pwR K q (1 * (1 + 2) + 1 * (1 + 2)) = pwR K (pwR K q 2) 3 := by rw [Migdal.pw_pw]
  have e8 : pwR K q (2 * (2 + 2)) = pwR K (pwR K q 2) 4 := by rw [Migdal.pw_pw]
  have e3 : K.mul (pwR K q (1 * (1 + 2))) (pwR K q (1 * (1 + 2))) = pwR K q (1 * (1 + 2) + 1 * (1 + 2)) := by rw [GKS.pwR_add]
  have g3 : pwR K (pwR K q 2) 3 = K.mul (K.mul (pwR K q 2) (pwR K q 2)) (pwR K q 2) := by
    show K.mul (K.mul (K.mul K.one (pwR K q 2)) (pwR K q 2)) (pwR K q 2) = _; lib_ring
  have g4 : pwR K (pwR K q 2) 4 = K.mul (K.mul (K.mul (pwR K q 2) (pwR K q 2)) (pwR K q 2)) (pwR K q 2) := by
    show K.mul (K.mul (K.mul (K.mul K.one (pwR K q 2)) (pwR K q 2)) (pwR K q 2)) (pwR K q 2) = _; lib_ring
  rw [e6, g3] at e3
  rw [e8, g4]
  have z : pwR K q (0 * (0 + 2)) = K.one := rfl
  show O.le (K.mul (K.add (K.mul (two K) K.zero) (K.mul (K.mul (cN K 1) (pwR K q (0 * (0 + 2)))) (K.mul (cN K 2) (pwR K q (1 * (1 + 2))))))
      (K.mul (cN K 2) (pwR K q (1 * (1 + 2)))))
    (K.mul (K.add (K.mul (cN K 1) (pwR K q (0 * (0 + 2)))) (K.mul (cN K 3) (K.mul (K.mul (K.mul (pwR K q 2) (pwR K q 2)) (pwR K q 2)) (pwR K q 2))))
      (K.add K.zero (K.mul (K.mul (cN K 1) (pwR K q (0 * (0 + 2)))) (K.mul (cN K 1) (pwR K q (0 * (0 + 2)))))))
  rw [z]
  have c1 : cN K 1 = K.one := SU2CharExp.cN_one K
  have c2 : cN K 2 = K.add K.one K.one := by rw [show (2 : Nat) = 1 + 1 from rfl, cN_add, SU2CharExp.cN_one]
  have c3 : cN K 3 = K.add (K.add K.one K.one) K.one := by rw [show (3 : Nat) = 2 + 1 from rfl, cN_add, c2, SU2CharExp.cN_one]
  rw [c1, c2, c3]
  generalize pwR K q (1 * (1 + 2)) = c at e3 ⊢
  generalize pwR K q 2 = Q at e3 hQ0 ⊢
  have ht : O.le K.zero (K.add K.one (K.neg Q)) ∨ O.le K.zero (K.add Q (K.neg K.one)) := by
    cases O.le_total Q K.one with
    | inl h => exact Or.inl (HeatV.sub_nn K O _ _ h)
    | inr h => exact Or.inr (HeatV.sub_nn K O _ _ h)
  have sq : O.le K.zero (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q))) := by
    cases ht with
    | inl h => exact O.mul_nonneg _ _ h h
    | inr h => rw [show K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q)) = K.mul (K.add Q (K.neg K.one)) (K.add Q (K.neg K.one)) by lib_ring]; exact O.mul_nonneg _ _ h h
  have pos : O.le K.zero (K.add (K.add K.one (K.mul (two K) Q)) (K.mul (K.add (K.add K.one K.one) K.one) (K.mul Q Q))) := by
    have t := O.mul_nonneg _ _ hQ0 hQ0
    have tw : O.le K.zero (two K) := by
      have := O.add_le_add _ _ _ _ h1 h1; rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this
    have t3 : O.le K.zero (K.add (K.add K.one K.one) K.one) := by
      have := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ h1 h1) h1; rw [show K.add (K.add K.zero K.zero) K.zero = K.zero by lib_ring] at this; exact this
    have := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ h1 (O.mul_nonneg _ _ tw hQ0)) (O.mul_nonneg _ _ t3 t)
    rw [show K.add (K.add K.zero K.zero) K.zero = K.zero by lib_ring] at this; exact this
  have X := O.mul_nonneg _ _ sq pos
  have F4 : K.mul (K.add (K.mul (two K) K.zero) (K.mul (K.mul K.one K.one) (K.mul (K.add K.one K.one) c))) (K.mul (K.add K.one K.one) c)
      = K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.mul Q Q) Q) := by
    rw [← e3]; unfold two; lib_ring
  rw [F4]
  refine O.le_trans _ _ _ (HeatV.le_add_nn K O _ _ X) (TripleE.le_of_eq' K O _ _ ?_)
  unfold two; lib_ring

/-- **heat kernel, n = 0 core of L1**: the half-boundary ratio t_m ≤ v_m for all m, and t is nondecreasing -/
theorem heat_TV (F : OField.OF K O) (h1 : O.le K.zero K.one) (q : R) (hq0 : O.le K.zero q) (hq1 : O.le (pwR K q 2) K.one)
    (hYne : ∀ j, Yh K q j ≠ K.zero) (m : Nat) :
    TV K O (Yh K q) m ∧ O.le (K.mul (Nn K (Yh K q) m) (Dd K (Yh K q) (m + 1))) (K.mul (Nn K (Yh K q) (m + 1)) (Dd K (Yh K q) m)) := by
  have hY : ∀ j, O.le K.zero (Yh K q j) := fun j =>
    O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (AreaLower.pw_nn K O q hq0 h1 _)
  have t := tv_all K O F (Yh K q) hY hYne (heat_TV0 K O h1 q hq0) (heat_VV K O h1 q hq0 hq1) m
  exact ⟨t, t_mono K O (Yh K q) hY m t⟩

/-- bounded version: only Y_1 … Y_M nonzero and v nondecreasing below M are used -/
theorem tv_upto (F : OField.OF K O) (Y : Nat → R) (hY : ∀ j, O.le K.zero (Y j)) (M : Nat)
    (hYne : ∀ j, j ≤ M → Y j ≠ K.zero) (h0 : TV K O Y 0) (hv : ∀ m, m + 1 ≤ M → VV K O Y m) :
    ∀ m, m ≤ M → TV K O Y m
  | 0, _ => h0
  | m + 1, hm => by
    have ih := tv_upto F Y hY M hYne h0 hv m (Nat.le_of_succ_le hm)
    have hv' := hv m hm
    unfold TV at *; unfold VV at hv'
    rw [Nn_succ, Dd_succ]
    show O.le (K.mul (K.add (Nn K Y m) (K.mul (Y (m + 1)) (K.add (Y m) (Y (m + 2))))) (Y (m + 2)))
      (K.mul (K.add (Y (m + 1)) (Y (m + 3))) (K.add (Dd K Y m) (K.mul (Y (m + 1)) (Y (m + 1)))))
    apply GridQ.cancel K O F (Y (m + 1)) _ _ (hY _) (hYne _ hm)
    have hD : O.le K.zero (Dd K Y m) := by
      unfold Dd
      have : ∀ k, O.le K.zero (sumN K (fun j => K.mul (Y j) (Y j)) k) := by
        intro k; induction k with
        | zero => exact O.le_refl _
        | succ k ih => have := O.add_le_add _ _ _ _ ih (O.mul_nonneg _ _ (hY k) (hY k)); rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this
      exact this _
    have s1 := O.mul_le_mul_right _ _ _ ih (hY (m + 2))
    have s2 := O.mul_le_mul_right _ _ _ hv' hD
    have s3 := O.mul_le_mul_right _ _ _ hv' (O.mul_nonneg _ _ (hY (m + 1)) (hY (m + 1)))
    have s := O.add_le_add _ _ _ _ (O.le_trans _ _ _ s1 (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) s2)) s3
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s (TripleE.le_of_eq' K O _ _ ?_))
    · lib_ring
    · lib_ring

theorem Dd_nn (Y : Nat → R) (hY : ∀ j, O.le K.zero (Y j)) (m : Nat) : O.le K.zero (Dd K Y m) := by
  unfold Dd
  have : ∀ k, O.le K.zero (sumN K (fun j => K.mul (Y j) (Y j)) k) := by
    intro k; induction k with
    | zero => exact O.le_refl _
    | succ k ih => have := O.add_le_add _ _ _ _ ih (O.mul_nonneg _ _ (hY k) (hY k)); rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this
  exact this _

theorem Dd_ne (Y : Nat → R) (hY : ∀ j, O.le K.zero (Y j)) (h0 : Y 0 ≠ K.zero) (m : Nat) : Dd K Y m ≠ K.zero := by
  intro e
  have lo : O.le (K.mul (Y 0) (Y 0)) (Dd K Y m) := by
    unfold Dd
    have : ∀ k, O.le (K.mul (Y 0) (Y 0)) (sumN K (fun j => K.mul (Y j) (Y j)) (k + 1)) := by
      intro k; induction k with
      | zero => show O.le _ (K.add K.zero _); rw [show K.add K.zero (K.mul (Y 0) (Y 0)) = K.mul (Y 0) (Y 0) by lib_ring]; exact O.le_refl _
      | succ k ih => exact O.le_trans _ _ _ ih (HeatV.le_add_nn K O _ _ (O.mul_nonneg _ _ (hY _) (hY _)))
    exact this m
  rw [e] at lo
  exact h0 (O.pos_mul_eq_zero _ _ (hY 0) h0 (O.le_antisymm _ _ lo (O.mul_nonneg _ _ (hY 0) (hY 0))))

/-- **ratio chain**: t_m ≤ t_{m+d} (cleared: N_m D_{m+d} ≤ N_{m+d} D_m) -/
theorem t_chain (F : OField.OF K O) (Y : Nat → R) (hY : ∀ j, O.le K.zero (Y j)) (h0 : Y 0 ≠ K.zero) (m : Nat)
    (hmono : ∀ k, m ≤ k → O.le (K.mul (Nn K Y k) (Dd K Y (k + 1))) (K.mul (Nn K Y (k + 1)) (Dd K Y k))) :
    ∀ d, O.le (K.mul (Nn K Y m) (Dd K Y (m + d))) (K.mul (Nn K Y (m + d)) (Dd K Y m))
  | 0 => by rw [Nat.add_zero, K.mul_comm]; exact O.le_refl _
  | d + 1 => by
    have ih := t_chain F Y hY h0 m hmono d
    have hk := hmono (m + d) (Nat.le_add_right _ _)
    show O.le (K.mul (Nn K Y m) (Dd K Y (m + d + 1))) (K.mul (Nn K Y (m + d + 1)) (Dd K Y m))
    apply GridQ.cancel K O F (Dd K Y (m + d)) _ _ (Dd_nn K O Y hY _) (Dd_ne K O Y hY h0 _)
    have s1 := O.mul_le_mul_right _ _ _ ih (Dd_nn K O Y hY (m + d + 1))
    have s2 := O.mul_le_mul_right _ _ _ hk (Dd_nn K O Y hY m)
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s1 (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_)
      (O.le_trans _ _ _ s2 (TripleE.le_of_eq' K O _ _ ?_))))
    · lib_ring
    · lib_ring
    · lib_ring

def ltb : Nat → Nat → Bool
  | _, 0 => false
  | 0, _ + 1 => true
  | j + 1, L + 1 => ltb j L

theorem ltb_t : ∀ j L, j < L → ltb j L = true
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | j + 1, L + 1, h => ltb_t j L (Nat.lt_of_succ_lt_succ h)

theorem ltb_f : ∀ j L, L ≤ j → ltb j L = false
  | j, 0, _ => by cases j <;> rfl
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | j + 1, L + 1, h => ltb_f j L (Nat.le_of_succ_le_succ h)

/-- the heat kernel truncated at L -/
def Yt (q : R) (L j : Nat) : R := cond (ltb j L) (Yh K q j) K.zero

theorem Yt_lt (q : R) (L j : Nat) (h : j < L) : Yt K q L j = Yh K q j := by unfold Yt; rw [ltb_t j L h]; rfl
theorem Yt_ge (q : R) (L j : Nat) (h : L ≤ j) : Yt K q L j = K.zero := by unfold Yt; rw [ltb_f j L h]; rfl

theorem Yt_nn (h1 : O.le K.zero K.one) (q : R) (hq0 : O.le K.zero q) (L j : Nat) : O.le K.zero (Yt K q L j) := by
  unfold Yt
  cases ltb j L with
  | true => exact O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (AreaLower.pw_nn K O q hq0 h1 _)
  | false => exact O.le_refl _

theorem sum_congr (f g : Nat → R) : ∀ n, (∀ j, j < n → f j = g j) → sumN K f n = sumN K g n
  | 0, _ => rfl
  | n + 1, h => by
    show K.add (sumN K f n) (f n) = K.add (sumN K g n) (g n)
    rw [sum_congr f g n (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self n))), h n (Nat.lt_succ_self n)]

theorem TV_congr (Y Z : Nat → R) (m : Nat) (h : ∀ j, j ≤ m + 2 → Y j = Z j) (t : TV K O Z m) : TV K O Y m := by
  have hl : ∀ j, j < m + 3 → Y j = Z j := fun j hj => h j (Nat.le_of_lt_succ hj)
  have e1 : Nn K Y m = Nn K Z m := by
    unfold Nn
    rw [sum_congr K _ _ m (fun j hj => by
      show K.mul (Y j) (Y (j + 1)) = K.mul (Z j) (Z (j + 1))
      rw [hl j (Nat.lt_of_lt_of_le hj (Nat.le_add_right m 3)), hl (j + 1) (Nat.lt_of_lt_of_le (Nat.succ_lt_succ hj) (Nat.le_add_right _ 2))]),
      hl m (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_add_right _ 2)), hl (m + 1) (Nat.lt_of_lt_of_le (Nat.lt_succ_self (m + 1)) (Nat.le_add_right _ 1))]
  have e2 : Dd K Y m = Dd K Z m := by
    unfold Dd
    rw [sum_congr K _ _ (m + 1) (fun j hj => by
      show K.mul (Y j) (Y j) = K.mul (Z j) (Z j)
      rw [hl j (Nat.lt_of_lt_of_le hj (Nat.le_add_right _ 2))])]
  unfold TV at *
  rw [e1, e2, hl (m + 1) (Nat.lt_of_lt_of_le (Nat.lt_succ_self (m + 1)) (Nat.le_add_right _ 1)),
    hl m (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_add_right _ 2)), hl (m + 2) (Nat.lt_succ_self _)]
  exact t

theorem lt3 (m M k : Nat) (h : m < M) (hk : k ≤ 3) : m + k < M + 3 :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_right h k) (Nat.add_le_add_left hk M)

/-- **truncated heat kernel (L = M + 3): t_m ≤ v_m for all m**, under the cut condition
  (Y_M + Y_{M+2})Y_{M+2} ≤ Y_{M+1}² -/
theorem heat_trunc_TV (F : OField.OF K O) (h1 : O.le K.zero K.one) (q : R) (hq0 : O.le K.zero q) (hq1 : O.le (pwR K q 2) K.one)
    (hYne : ∀ j, Yh K q j ≠ K.zero) (M : Nat)
    (hcut : O.le (K.mul (K.add (Yh K q M) (Yh K q (M + 2))) (Yh K q (M + 2))) (K.mul (Yh K q (M + 1)) (Yh K q (M + 1)))) :
    ∀ m, TV K O (Yt K q (M + 3)) m := by
  have hY := Yt_nn K O h1 q hq0 (M + 3)
  have lt : ∀ j, j < M + 3 → Yt K q (M + 3) j = Yh K q j := fun j h => Yt_lt K q (M + 3) j h
  have ge : ∀ j, M + 3 ≤ j → Yt K q (M + 3) j = K.zero := fun j h => Yt_ge K q (M + 3) j h
  have vv : ∀ m, m + 1 ≤ M + 2 → VV K O (Yt K q (M + 3)) m := by
    intro m hm
    unfold VV
    cases Nat.lt_or_ge m M with
    | inl hl =>
      rw [lt m (lt3 m M 0 hl (Nat.zero_le _)), lt (m + 1) (lt3 m M 1 hl (by decide)), lt (m + 2) (lt3 m M 2 hl (by decide)),
        lt (m + 3) (lt3 m M 3 hl (Nat.le_refl _))]
      exact heat_VV K O h1 q hq0 hq1 m
    | inr hg =>
      cases Nat.lt_or_ge m (M + 1) with
      | inl hl =>
        have e : m = M := Nat.le_antisymm (Nat.le_of_lt_succ hl) hg
        subst e
        rw [lt m (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_add_right (m + 1) 2)),
          lt (m + 1) (Nat.add_lt_add_left (by decide) m), lt (m + 2) (Nat.add_lt_add_left (by decide) m), ge (m + 3) (Nat.le_refl _)]
        refine O.le_trans _ _ _ hcut (TripleE.le_of_eq' K O _ _ ?_)
        lib_ring
      | inr hg2 =>
        have e : m = M + 1 := Nat.le_antisymm (Nat.le_of_succ_le_succ hm) hg2
        subst e
        rw [ge (M + 1 + 2) (Nat.le_refl _)]
        refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.mul_nonneg _ _ (O.add_le_add _ _ _ _ (hY _) (hY _) |> fun h => by rw [show K.add K.zero K.zero = K.zero by lib_ring] at h; exact h) (hY _))
        lib_ring
  have up := tv_upto K O F (Yt K q (M + 3)) hY (M + 2)
    (fun j hj => by rw [lt j (Nat.lt_succ_of_le hj)]; exact hYne j)
    (TV_congr K O _ _ 0 (fun j hj => lt j (Nat.lt_of_le_of_lt hj (Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) (Nat.le_add_left 3 M)))) (heat_TV0 K O h1 q hq0))
    vv
  intro m
  cases Nat.lt_or_ge m (M + 3) with
  | inl hl => exact up m (Nat.le_of_lt_succ hl)
  | inr hg =>
    unfold TV
    rw [ge (m + 1) (Nat.le_trans hg (Nat.le_succ m))]
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring : K.mul (Nn K (Yt K q (M + 3)) m) K.zero = K.zero)) ?_
    exact O.mul_nonneg _ _ (O.add_le_add _ _ _ _ (hY _) (hY _) |> fun h => by rw [show K.add K.zero K.zero = K.zero by lib_ring] at h; exact h) (Dd_nn K O _ hY m)

/-- **R(0; a, b) core for the truncated heat kernel**: t_m ≤ t_{m+d} for all m, d; at m + d ≥ L − 1 the right side is
  the full ratio 2Σ Y_jY_{j+1} / Σ Y_j² -/
theorem heat_trunc_chain (F : OField.OF K O) (h1 : O.le K.zero K.one) (q : R) (hq0 : O.le K.zero q) (hq1 : O.le (pwR K q 2) K.one)
    (hYne : ∀ j, Yh K q j ≠ K.zero) (M : Nat)
    (hcut : O.le (K.mul (K.add (Yh K q M) (Yh K q (M + 2))) (Yh K q (M + 2))) (K.mul (Yh K q (M + 1)) (Yh K q (M + 1))))
    (m d : Nat) :
    O.le (K.mul (Nn K (Yt K q (M + 3)) m) (Dd K (Yt K q (M + 3)) (m + d))) (K.mul (Nn K (Yt K q (M + 3)) (m + d)) (Dd K (Yt K q (M + 3)) m)) := by
  have hY := Yt_nn K O h1 q hq0 (M + 3)
  have tv := heat_trunc_TV K O F h1 q hq0 hq1 hYne M hcut
  have h0 : Yt K q (M + 3) 0 ≠ K.zero := by rw [Yt_lt K q (M + 3) 0 (Nat.zero_lt_succ _)]; exact hYne 0
  exact t_chain K O F _ hY h0 m (fun k _ => t_mono K O _ hY k (tv k)) d

end HalfRatio

#print axioms HalfRatio.Nn_succ
#print axioms HalfRatio.tv_step
#print axioms HalfRatio.t_mono
#print axioms HalfRatio.tv_all
#print axioms HalfRatio.heat_VV
#print axioms HalfRatio.heat_TV0
#print axioms HalfRatio.heat_TV
#print axioms HalfRatio.tv_upto
#print axioms HalfRatio.Dd_ne
#print axioms HalfRatio.t_chain
#print axioms HalfRatio.TV_congr
#print axioms HalfRatio.heat_trunc_TV
#print axioms HalfRatio.heat_trunc_chain
