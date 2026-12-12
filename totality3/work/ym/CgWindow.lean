/-
  ym/CgWindow — T45, G44-L1 wiring: the Clebsch–Gordan row sums are window sums of the list coefficients,
    Σ_k cg(j, k, j+e) b_k = Σ_{i ≤ j} b_{e+2i},      Σ_k cg(n+d, k, n) b_k = Σ_{i ≤ n} b_{d+2i}.
  So Ψ_n(a) = Window.P (a−n) (n+1) for a ≥ n. Lean 4 core only, no axioms.
-/
import ym.Window
import ym.Fusion

namespace CgWindow

open YMChain LinkIntegral SU2Char QBinom HeatPair SU2Haar

variable {R : Type} (K : DetChain.CRing R)

theorem dl_shift (s t : Nat) : ∀ A, dl (s + A) (t + A) = dl s t
  | 0 => rfl
  | A + 1 => dl_shift s t A

theorem dot_nil (m : Nat) (f : Nat → R) : dot K m [] f = K.zero := rfl

theorem dot_dl_zero : ∀ (p : List R) (m t : Nat), t < m → dot K m p (fun k => cN K (dl k t)) = K.zero
  | [], _, _, _ => rfl
  | c :: p, m, t, h => by
    show K.add (K.mul c (cN K (dl m t))) (dot K (m + 1) p (fun k => cN K (dl k t))) = K.zero
    rw [dl_gt m t h, dot_dl_zero p (m + 1) t (Nat.lt_succ_of_lt h)]
    show K.add (K.mul c K.zero) K.zero = K.zero; lib_ring

theorem dot_dl : ∀ (p : List R) (m B : Nat), dot K m p (fun k => cN K (dl k (m + B))) = co K p B
  | [], _, _ => rfl
  | c :: p, m, 0 => by
    show K.add (K.mul c (cN K (dl m (m + 0)))) (dot K (m + 1) p (fun k => cN K (dl k (m + 0)))) = c
    rw [Nat.add_zero, dl_self, dot_dl_zero K p (m + 1) m (Nat.lt_succ_self m)]
    show K.add (K.mul c (K.add K.one K.zero)) K.zero = c; lib_ring
  | c :: p, m, B + 1 => by
    show K.add (K.mul c (cN K (dl m (m + (B + 1))))) (dot K (m + 1) p (fun k => cN K (dl k (m + (B + 1))))) = co K p B
    rw [dl_lt m (m + (B + 1)) (Nat.lt_add_of_pos_right (Nat.succ_pos B)), show m + (B + 1) = m + 1 + B by lib_nat,
      dot_dl p (m + 1) B]
    show K.add (K.mul c K.zero) (co K p B) = co K p B; lib_ring

theorem dot_zero : ∀ (m : Nat) (p : List R), dot K m p (fun _ => K.zero) = K.zero
  | _, [] => rfl
  | m, c :: p => by show K.add (K.mul c K.zero) (dot K (m + 1) p (fun _ => K.zero)) = K.zero; rw [dot_zero (m + 1) p]; lib_ring

theorem sum_co_nil : ∀ (f : Nat → Nat) (n : Nat), sumN K (fun i => co K [] (f i)) n = K.zero
  | _, 0 => rfl
  | f, n + 1 => by show K.add (sumN K (fun i => co K [] (f i)) n) K.zero = K.zero; rw [sum_co_nil f n]; lib_ring

/-- j ≤ n form -/
theorem row_lo : ∀ (j e : Nat) (b : List R),
    dot K 0 b (fun k => cN K (Fusion.cg j k (j + e))) = sumN K (fun i => co K b (e + 2 * i)) (j + 1)
  | 0, e, b => by
    show dot K 0 b (fun k => cN K (dl k (0 + e))) = K.add K.zero (co K b (e + 2 * 0))
    rw [dot_dl, Nat.add_zero]; lib_ring
  | j + 1, e, [] => by rw [sum_co_nil]; rfl
  | j + 1, e, c :: b => by
    show K.add (K.mul c (cN K (Fusion.cg (j + 1) 0 (j + 1 + e)))) (dot K 1 b (fun k => cN K (Fusion.cg (j + 1) k (j + 1 + e)))) = _
    rw [Fusion.dot_succ]
    show K.add (K.mul c (cN K (dl (j + 1) (j + 1 + e))))
      (dot K 0 b (fun k => cN K (Fusion.cg j k (j + 1 + e) + dl (k + j + 2) (j + 1 + e)))) = _
    rw [dot_ext K _ (fun k => K.add (cN K (Fusion.cg j k (j + (e + 1)))) (cN K (dl (k + j + 2) (j + 1 + e))))
      (fun k => by rw [cN_add, show j + 1 + e = j + (e + 1) by lib_nat]), dot_fadd, row_lo j (e + 1) b]
    rw [QBinom.sumN_shift K (fun i => co K (c :: b) (e + 2 * i)) (j + 1)]
    have e1 : sumN K (fun i => co K (c :: b) (e + 2 * (i + 1))) (j + 1) = sumN K (fun i => co K b (e + 1 + 2 * i)) (j + 1) :=
      sumN_ext K _ _ (fun i => by rw [show e + 2 * (i + 1) = (e + 1 + 2 * i) + 1 by lib_nat]; rfl) _
    rw [e1, Nat.mul_zero, Nat.add_zero]
    cases e with
    | zero =>
      rw [dot_ext K _ (fun _ => K.zero) (fun k => by
          rw [dl_gt (k + j + 2) (j + 1 + 0) (by
            show j + 1 < k + j + 2
            exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (j + 1)) (by rw [show k + j + 2 = (j + 2) + k by lib_nat]; exact Nat.le_add_right _ _))]; rfl),
        dot_zero, show j + 1 + 0 = j + 1 from rfl, dl_self, SU2CharExp.cN_one]
      show _ = K.add c _
      lib_ring
    | succ e =>
      rw [dl_lt (j + 1) (j + 1 + (e + 1)) (Nat.lt_add_of_pos_right (Nat.succ_pos e)),
        dot_ext K _ (fun k => cN K (dl k (0 + e))) (fun k => by
          rw [show k + j + 2 = k + (j + 2) by lib_nat, show j + 1 + (e + 1) = e + (j + 2) by lib_nat, dl_shift, Nat.zero_add]),
        dot_dl]
      show _ = K.add (co K b e) _
      show K.add (K.mul c K.zero) _ = _
      lib_ring

/-- **j ≥ n form: the CG row sum is a window sum** -/
theorem row_hi (n : Nat) : ∀ (d : Nat) (b : List R),
    dot K 0 b (fun k => cN K (Fusion.cg (n + d) k n)) = sumN K (fun i => co K b (d + 2 * i)) (n + 1)
  | 0, b => by
    have := row_lo K n 0 b
    rw [Nat.add_zero] at this
    rw [Nat.add_zero, this]
  | d + 1, [] => by rw [sum_co_nil]; rfl
  | d + 1, c :: b => by
    show K.add (K.mul c (cN K (Fusion.cg (n + d + 1) 0 n))) (dot K 1 b (fun k => cN K (Fusion.cg (n + d + 1) k n))) = _
    rw [Fusion.dot_succ]
    show K.add (K.mul c (cN K (dl (n + d + 1) n)))
      (dot K 0 b (fun k => cN K (Fusion.cg (n + d) k n + dl (k + (n + d) + 2) n))) = _
    rw [dl_gt (n + d + 1) n (Nat.lt_succ_of_le (Nat.le_add_right n d)),
      dot_ext K _ (fun k => cN K (Fusion.cg (n + d) k n)) (fun k => by
        rw [dl_gt (k + (n + d) + 2) n (Nat.lt_of_lt_of_le (Nat.lt_succ_self n)
          (by rw [show k + (n + d) + 2 = (n + 1) + (k + d + 1) by lib_nat]; exact Nat.le_add_right _ _))]; rfl),
      row_hi n d b]
    rw [sumN_ext K (fun i => co K (c :: b) (d + 1 + 2 * i)) (fun i => co K b (d + 2 * i))
      (fun i => by rw [show d + 1 + 2 * i = (d + 2 * i) + 1 by lib_nat]; rfl)]
    show K.add (K.mul c K.zero) _ = _
    lib_ring

/-- the CG row sum Ψ_t(j) = Σ_k cg(j,k,t) b_k -/
def Psi (b : List R) (j t : Nat) : R := dot K 0 b (fun k => cN K (Fusion.cg j k t))

theorem Psi_lo (b : List R) (j e : Nat) : Psi K b j (j + e) = Window.P K (co K b) e (j + 1) := by
  unfold Psi Window.P; rw [row_lo]

theorem Psi_hi (b : List R) (n d : Nat) : Psi K b (n + d) n = Window.P K (co K b) d (n + 1) := by
  unfold Psi Window.P; rw [row_hi]

/-- **rows below the level (a < n = a + e + 1)**: the row-ratio determinant is Window.Del -/
theorem det_lo (b : List R) (a e : Nat) :
    K.add (K.mul (Psi K b (a + 1) (a + e + 2)) (Psi K b a (a + e + 1)))
      (K.neg (K.mul (Psi K b a (a + e + 2)) (Psi K b (a + 1) (a + e + 1))))
      = Window.Del K (co K b) e (a + 1) := by
  rw [show a + e + 2 = (a + 1) + (e + 1) by lib_nat, Psi_lo, show a + e + 1 = a + (e + 1) by lib_nat, Psi_lo,
    show a + 1 + (e + 1) = a + (e + 2) by lib_nat, Psi_lo, show a + (e + 1) = (a + 1) + e by lib_nat, Psi_lo]
  unfold Window.Del
  rw [show e + 2 = e + 1 + 1 from rfl, K.mul_comm (Window.P K (co K b) (e + 1 + 1) (a + 1))]

/-- **rows above the level (a = n + d + 1)** -/
theorem det_hi (b : List R) (n d : Nat) :
    K.add (K.mul (Psi K b (n + d + 2) (n + 1)) (Psi K b (n + d + 1) n))
      (K.neg (K.mul (Psi K b (n + d + 1) (n + 1)) (Psi K b (n + d + 2) n)))
      = Window.Del K (co K b) d (n + 1) := by
  rw [show n + d + 2 = (n + 1) + (d + 1) by lib_nat, Psi_hi, show n + d + 1 = n + (d + 1) by lib_nat, Psi_hi,
    show n + (d + 1) = (n + 1) + d by lib_nat, Psi_hi, show n + 1 + (d + 1) = n + (d + 2) by lib_nat, Psi_hi]
  unfold Window.Del
  rw [show d + 2 = d + 1 + 1 from rfl]

/-- the sequence shifted by one with a zero in front (Y_{−1} = 0) -/
def Zs (Y : Nat → R) : Nat → R
  | 0 => K.zero
  | j + 1 => Y j

theorem PZ1 (Y : Nat → R) (l : Nat) : Window.P K (Zs K Y) 1 l = Window.P K Y 0 l := by
  unfold Window.P
  exact sumN_ext K _ _ (fun i => by rw [show 1 + 2 * i = (0 + 2 * i) + 1 by lib_nat]; rfl) l

theorem PZ2 (Y : Nat → R) (l : Nat) : Window.P K (Zs K Y) 2 l = Window.P K Y 1 l := by
  unfold Window.P
  exact sumN_ext K _ _ (fun i => by rw [show 2 + 2 * i = (1 + 2 * i) + 1 by lib_nat]; rfl) l

theorem PZ0 (Y : Nat → R) (l : Nat) : Window.P K (Zs K Y) 0 (l + 1) = Window.P K Y 1 l := by
  rw [Window.P_shift, PZ2]; show K.add K.zero _ = _; lib_ring

/-- **the diagonal row a = n**: the determinant is Window.Del of the shifted sequence at d = 0 -/
theorem det_mid (b : List R) (n : Nat) :
    K.add (K.mul (Psi K b (n + 1) (n + 1)) (Psi K b n n))
      (K.neg (K.mul (Psi K b n (n + 1)) (Psi K b (n + 1) n)))
      = Window.Del K (Zs K (co K b)) 0 (n + 1) := by
  have h1 : Psi K b (n + 1) (n + 1) = Window.P K (co K b) 0 (n + 2) := Psi_hi K b (n + 1) 0
  have h2 : Psi K b n n = Window.P K (co K b) 0 (n + 1) := Psi_hi K b n 0
  have h3 : Psi K b n (n + 1) = Window.P K (co K b) 1 (n + 1) := Psi_lo K b n 1
  have h4 : Psi K b (n + 1) n = Window.P K (co K b) 1 (n + 1) := Psi_hi K b n 1
  rw [h1, h2, h3, h4]
  unfold Window.Del
  rw [show (0 : Nat) + 1 = 1 from rfl, PZ1, PZ1, PZ0, PZ2]

variable (O : ORing K)

/-- v-monotonicity passes to the shifted sequence, given the base t_0 ≤ v_0 (Y_1² ≤ (Y_0 + Y_2)Y_0) -/
theorem VV_Zs (Y : Nat → R) (hv : ∀ m, HalfRatio.VV K O Y m)
    (h0 : O.le (K.mul (Y 1) (Y 1)) (K.mul (K.add (Y 0) (Y 2)) (Y 0))) : ∀ m, HalfRatio.VV K O (Zs K Y) m
  | 0 => by
    unfold HalfRatio.VV
    show O.le (K.mul (K.add K.zero (Y 1)) (Y 1)) (K.mul (K.add (Y 0) (Y 2)) (Y 0))
    rw [show K.add K.zero (Y 1) = Y 1 by lib_ring]; exact h0
  | m + 1 => hv m

end CgWindow
#print axioms CgWindow.row_lo
#print axioms CgWindow.row_hi
#print axioms CgWindow.det_lo
#print axioms CgWindow.det_hi
#print axioms CgWindow.det_mid
#print axioms CgWindow.VV_Zs
