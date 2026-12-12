/-
  ym/LC0 — T45, G44 (A) at n = 0: the bond-moving product c = X·X of a v-good list satisfies 3c₁² ≥ 4c₀c₂,
  i.e. a = c/(n+1) is log-concave at its first interior index (a₁² ≥ a₀a₂). Proof: two Lagrange identities and the
  telescoping of same-width atoms (Lagrange.core0_sums) applied to Y = (0, X₀, X₁, …). Lean 4 core only, no axioms.
-/
import ym.Lagrange

namespace LC0

open YMChain LinkIntegral SU2Char QBinom HeatPair MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem sum_zero_tail (f : Nat → R) (M : Nat) (hf : ∀ i, M ≤ i → f i = K.zero) : ∀ T, sumN K f (M + T) = sumN K f M
  | 0 => rfl
  | T + 1 => by
    show K.add (sumN K f (M + T)) (f (M + T)) = sumN K f M
    rw [sum_zero_tail f M hf T, hf (M + T) (Nat.le_add_right _ _)]; lib_ring

theorem sum_shift0 (f : Nat → R) (h0 : f 0 = K.zero) (N : Nat) : sumN K f (N + 1) = sumN K (fun i => f (i + 1)) N := by
  rw [sumN_shift, h0]; lib_ring

theorem chi_pair (x : Nat → R) : ∀ N,
    sumN K (fun j => K.mul (x j) (L1Full.chi1f K x j)) (N + 1)
      = K.add (K.mul (K.add K.one K.one) (sumN K (fun j => K.mul (x j) (x (j + 1))) (N + 1))) (K.neg (K.mul (x N) (x (N + 1))))
  | 0 => by
    show K.add K.zero (K.mul (x 0) (x 1)) = K.add (K.mul (K.add K.one K.one) (K.add K.zero (K.mul (x 0) (x 1)))) (K.neg (K.mul (x 0) (x 1)))
    lib_ring
  | N + 1 => by
    show K.add (sumN K (fun j => K.mul (x j) (L1Full.chi1f K x j)) (N + 1)) (K.mul (x (N + 1)) (K.add (x N) (x (N + 2))))
      = K.add (K.mul (K.add K.one K.one) (K.add (sumN K (fun j => K.mul (x j) (x (j + 1))) (N + 1)) (K.mul (x (N + 1)) (x (N + 2)))))
          (K.neg (K.mul (x (N + 1)) (x (N + 2))))
    rw [chi_pair x N]; lib_ring

theorem psi0 (X : List R) (k : Nat) : CgWindow.Psi K X k 0 = co K X k := by
  have := CgWindow.Psi_hi K X 0 k; rw [Nat.zero_add] at this; rw [this]
  show K.add K.zero (co K X (k + 2 * 0)) = co K X k; rw [Nat.mul_zero, Nat.add_zero]; lib_ring

theorem psi1 (X : List R) (j : Nat) : CgWindow.Psi K X j 1 = L1Full.chi1f K (co K X) j := by
  cases j with
  | zero =>
    have := CgWindow.Psi_lo K X 0 1; rw [Nat.zero_add] at this; rw [this]
    show K.add K.zero (co K X (1 + 2 * 0)) = co K X 1; rw [Nat.mul_zero, Nat.add_zero]; lib_ring
  | succ j =>
    have := CgWindow.Psi_hi K X 1 j; rw [show 1 + j = j + 1 by lib_nat] at this; rw [this, Window.P_succ, Window.P_succ]
    show K.add (K.add K.zero (co K X (j + 2 * 0))) (co K X (j + 2 * 1)) = K.add (co K X j) (co K X (j + 2))
    rw [Nat.mul_zero, Nat.add_zero, Nat.mul_one]; lib_ring

/-- **a log-concave at the first index for products**: 4 c₀ c₂ ≤ 3 c₁² -/
theorem prod_lc0 (F : OField.OF K O) (X : List R) (hXg : L1Full.Good K O X) (M : Nat) (hX : X.length = M + 2) :
    O.le (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul (cgc K X X 0) (cgc K X X 2)))
      (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (cgc K X X 1) (cgc K X X 1))) := by
  have ⟨hb, hpos, hv, h0⟩ := hXg
  let x := co K X
  let Y := CgWindow.Zs K x
  have hz : ∀ t, M + 3 ≤ t → Y t = K.zero := fun t ht => by
    cases t with
    | zero => exact absurd ht (Nat.not_succ_le_zero _)
    | succ t => exact HeatLR.co_out K X t (by rw [hX]; exact Nat.le_of_succ_le_succ ht)
  have hY : ∀ j, O.le K.zero (Y j) := fun j => by cases j with
    | zero => exact O.le_refl _
    | succ j => exact hb j
  have hD : ∀ a k, O.le K.zero (Window.Dl K Y a (a + k)) := fun a k =>
    Window.dl_nn_t K O F Y hY (M + 3)
      (fun j hj => hpos j (by rw [hX]; exact Nat.lt_of_succ_lt_succ hj))
      hz (CgWindow.VV_Zs K O x hv h0) a k
  have core := Lagrange.core0_sums K O Y (M + 3) (M + 3) hz (Nat.le_refl _) hD
  have xz : ∀ i, M + 2 ≤ i → x i = K.zero := fun i hi => HeatLR.co_out K X i (by rw [hX]; exact hi)
  -- c's as sums
  have c0e : cgc K X X 0 = sumN K (fun j => K.mul (x j) (x j)) (M + 2) := by
    rw [OneStep.cgc_sum K X X (M + 1) 0 hX]; exact sumN_ext K _ _ (fun j => by rw [psi0]) _
  have c1e : cgc K X X 1 = sumN K (fun j => K.mul (x j) (L1Full.chi1f K x j)) (M + 2) := by
    rw [OneStep.cgc_sum K X X (M + 1) 1 hX]; exact sumN_ext K _ _ (fun j => by rw [psi1]) _
  have c02 : K.add (cgc K X X 0) (cgc K X X 2) = sumN K (fun k => K.mul (L1Full.chi1f K x k) (L1Full.chi1f K x k)) (M + 3) := by
    have ch := L1Full.chi1_sum K X x (M + 1) 0 (xz _ (Nat.le_refl _)) (xz _ (Nat.le_succ _))
    rw [OneStep.cgc_sum K X X (M + 1) 0 hX, OneStep.cgc_sum K X X (M + 1) 2 hX, ← sumN_add]
    rw [show M + 3 = M + 1 + 2 from rfl, sumN_ext K (fun k => K.mul (L1Full.chi1f K x k) (L1Full.chi1f K x k))
      (fun k => K.mul (L1Full.chi1f K x k) (CgWindow.Psi K X k (0 + 1))) (fun k => by rw [Nat.zero_add, psi1]), ch]
    exact sumN_ext K _ _ (fun j => by rw [show (0 : Nat) + 2 = 2 from rfl]; show _ = K.mul (co K X j) _; lib_ring) _
  -- sums in core
  have z1 : ∀ (f : Nat → R), (∀ i, M + 2 ≤ i → f i = K.zero) → sumN K f (M + 3) = sumN K f (M + 2) :=
    fun f hf => sum_zero_tail K f (M + 2) hf 1
  have eX2 : sumN K (fun i => K.mul (Y (i + 1)) (Y (i + 1))) (M + 3) = cgc K X X 0 := by
    rw [c0e]; exact z1 (fun i => K.mul (x i) (x i)) (fun i hi => by show K.mul (x i) (x i) = K.zero; rw [xz i hi]; lib_ring)
  have eY2 : sumN K (fun i => K.mul (Y i) (Y i)) (M + 3) = cgc K X X 0 := by
    rw [show M + 3 = (M + 2) + 1 from rfl, sum_shift0 K _ (by show K.mul K.zero K.zero = K.zero; lib_ring), c0e]; rfl
  have zchi : ∀ i, K.add (Y i) (Y (i + 2)) = L1Full.chi1f K x i := fun i => by
    cases i with
    | zero => show K.add K.zero (x 1) = x 1; lib_ring
    | succ i => rfl
  have eZ2 : sumN K (fun i => K.mul (K.add (Y i) (Y (i + 2))) (K.add (Y i) (Y (i + 2)))) (M + 3)
      = K.add (cgc K X X 0) (cgc K X X 2) := by
    rw [c02]; exact sumN_ext K _ _ (fun i => by rw [zchi]) _
  have eXZ : sumN K (fun i => K.mul (Y (i + 1)) (K.add (Y i) (Y (i + 2)))) (M + 3) = cgc K X X 1 := by
    rw [c1e, sumN_ext K _ (fun i => K.mul (x i) (L1Full.chi1f K x i)) (fun i => by rw [zchi]; rfl) (M + 3)]
    exact z1 _ (fun i hi => by show K.mul (x i) _ = K.zero; rw [xz i hi]; lib_ring)
  have eYX : sumN K (fun i => K.mul (Y i) (Y (i + 1))) (M + 3) = sumN K (fun j => K.mul (x j) (x (j + 1))) (M + 2) := by
    rw [show M + 3 = (M + 2) + 1 from rfl, sum_shift0 K _ (by show K.mul K.zero (x 0) = K.zero; lib_ring)]; rfl
  have c1P : cgc K X X 1 = K.mul (K.add K.one K.one) (sumN K (fun j => K.mul (x j) (x (j + 1))) (M + 2)) := by
    rw [c1e, show M + 2 = (M + 1) + 1 from rfl, chi_pair, xz (M + 1 + 1) (Nat.le_refl _)]; lib_ring
  rw [eX2, eY2, eZ2, eXZ, eYX] at core
  rw [c1P]
  rw [c1P] at core
  generalize sumN K (fun j => K.mul (x j) (x (j + 1))) (M + 2) = P at core ⊢
  generalize cgc K X X 0 = a at core ⊢
  generalize cgc K X X 2 = b at core ⊢
  have d := HeatV.sub_nn K O _ _ core
  have h1 : O.le K.zero K.one := by
    cases O.le_total K.zero K.one with
    | inl h => exact h
    | inr h =>
      have hn := HeatV.sub_nn K O _ _ h
      have := O.mul_nonneg _ _ hn hn
      rw [show K.mul (K.add K.zero (K.neg K.one)) (K.add K.zero (K.neg K.one)) = K.one by lib_ring] at this; exact this
  have four : O.le K.zero (K.add (K.add K.one K.one) (K.add K.one K.one)) := by
    have := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ h1 h1) (O.add_le_add _ _ _ _ h1 h1)
    rw [show K.add (K.add K.zero K.zero) (K.add K.zero K.zero) = K.zero by lib_ring] at this; exact this
  have t := O.mul_nonneg _ _ four d
  have := O.add_le_add _ _ _ _ t (O.le_refl (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul a b)))
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ ?_)) <;> lib_ring

end LC0
#print axioms LC0.prod_lc0
#print axioms LC0.sum_zero_tail
#print axioms LC0.sum_shift0
#print axioms LC0.chi_pair
#print axioms LC0.psi0
#print axioms LC0.psi1
