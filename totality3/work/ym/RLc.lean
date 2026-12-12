/-
  ym/RLc — T45, G54 by-product: for a v-good list the autocorrelation R_k = Σ_i x_i x_{i+k} is log-concave:
    R_k R_{k+2} ≤ R_{k+1}²   (every k),
  as one Cauchy–Binet value CB(S^{-(k+1)}x, S^{-k}x; x, Sx) whose integrand is a product of two m₁-minors (both ≤ 0).
  Lean 4 core only, no axioms.
-/
import ym.A2

namespace RLc

open YMChain QBinom CgWindow A1Ip A2Ip MigdalCone HeatPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem minor_zz (f g : Nat → R) (i j : Nat) : Lagrange.minor K (Zs K f) (Zs K g) (i + 1) (j + 1) = Lagrange.minor K f g i j := rfl

/-- minor(S^{-(k+1)}x, S^{-k}x)(i, i+w+1) ≤ 0 -/
theorem mzz (x : Nat → R)
    (hT : ∀ a w, O.le K.zero (K.add (K.mul (Zs K x (a + 1)) (Zs K x (a + w))) (K.neg (K.mul (Zs K x a) (Zs K x (a + w + 1)))))) :
    ∀ k i w, O.le (Lagrange.minor K (Zsn K (k + 1) x) (Zsn K k x) i (i + w + 1)) K.zero
  | 0, i, w => A1.s1 K O x hT i w
  | k + 1, i, w => by
    cases i with
    | zero =>
      show O.le (K.add (K.mul K.zero (Zsn K (k + 1) x (0 + w + 1))) (K.neg (K.mul (Zsn K (k + 1 + 1) x (0 + w + 1)) K.zero))) K.zero
      rw [show K.add (K.mul K.zero (Zsn K (k + 1) x (0 + w + 1))) (K.neg (K.mul (Zsn K (k + 1 + 1) x (0 + w + 1)) K.zero)) = K.zero by lib_ring]
      exact O.le_refl _
    | succ i =>
      rw [show i + 1 + w + 1 = i + w + 1 + 1 by lib_nat]
      exact mzz x hT k i w

/-- **autocorrelations of a v-good list are log-concave** -/
theorem r_lc (F : OField.OF K O) (X : List R) (hXg : L1Full.Good K O X) (M : Nat) (hX : X.length = M + 2) (k : Nat) :
    O.le (K.mul (Rk K (co K X) (M + 1 + 1) k) (Rk K (co K X) (M + 1 + 1) (k + 2)))
      (K.mul (Rk K (co K X) (M + 1 + 1) (k + 1)) (Rk K (co K X) (M + 1 + 1) (k + 1))) := by
  have ⟨hb, hpos, hv, h0⟩ := hXg
  let x := co K X
  have hzY : ∀ t, M + 3 ≤ t → Zs K x t = K.zero := fun t ht => by
    cases t with
    | zero => exact absurd ht (Nat.not_succ_le_zero _)
    | succ t => exact HeatLR.co_out K X t (by rw [hX]; exact Nat.le_of_succ_le_succ ht)
  have hY : ∀ j, O.le K.zero (Zs K x j) := fun j => by cases j with
    | zero => exact O.le_refl _
    | succ j => exact hb j
  have hD : ∀ a k, O.le K.zero (Window.Dl K (Zs K x) a (a + k)) := fun a k =>
    Window.dl_nn_t K O F (Zs K x) hY (M + 3)
      (fun j hj => hpos j (by rw [hX]; exact Nat.lt_of_succ_lt_succ hj))
      hzY (CgWindow.VV_Zs K O x hv h0) a k
  have hT : ∀ a w, O.le K.zero (K.add (K.mul (Zs K x (a + 1)) (Zs K x (a + w))) (K.neg (K.mul (Zs K x a) (Zs K x (a + w + 1))))) := by
    intro a w
    rw [← Lagrange.tail_minor K (Zs K x) (M + 3) hzY a w (M + 3) (by lib_nat_le)]
    exact CauchyBinet2.sum_nn K O _ (fun i => by rw [show a + w + i = a + i + w by lib_nat]; exact hD (a + i) w) _
  have hxz : ∀ t, M + 1 + 1 ≤ t → x t = K.zero := A1C.hzX K X (M + 1) hX
  have cb := CauchyBinet2.cb_nonneg K O (Zsn K (k + 1) x) (Zsn K k x) x (fun i => x (i + 1)) (M + 1 + 1 + (k + 1) + 0)
    (A1.split_lt _ (fun i w => A1.prod_np K O _ _ (mzz K O x hT k i w) (A2.u1 K O x hT i w)))
  have e1 : CauchyBinet2.ip K (Zsn K (k + 1) x) x (M + 1 + 1 + (k + 1) + 0) = Rk K x (M + 1 + 1) (k + 1) := by
    have := ipZS K x (M + 1 + 1) hxz (k + 1) 0 0
    rw [Nat.add_zero] at this; exact this
  have e2 : CauchyBinet2.ip K (Zsn K k x) (fun i => x (i + 1)) (M + 1 + 1 + (k + 1) + 0) = Rk K x (M + 1 + 1) (k + 1) := by
    have := ipZS K x (M + 1 + 1) hxz k 1 1
    rw [show M + 1 + 1 + k + 1 = M + 1 + 1 + (k + 1) + 0 by lib_nat] at this; exact this
  have e3 : CauchyBinet2.ip K (Zsn K (k + 1) x) (fun i => x (i + 1)) (M + 1 + 1 + (k + 1) + 0) = Rk K x (M + 1 + 1) (k + 2) := by
    have := ipZS K x (M + 1 + 1) hxz (k + 1) 1 0
    rw [show k + 1 + 1 = k + 2 by lib_nat] at this; exact this
  have e4 : CauchyBinet2.ip K (Zsn K k x) x (M + 1 + 1 + (k + 1) + 0) = Rk K x (M + 1 + 1) k := by
    have := ipZS K x (M + 1 + 1) hxz k 0 1
    rw [show M + 1 + 1 + k + 1 = M + 1 + 1 + (k + 1) + 0 by lib_nat, Nat.add_zero] at this; exact this
  rw [e1, e2, e3, e4] at cb
  show O.le (K.mul (Rk K x (M + 1 + 1) k) (Rk K x (M + 1 + 1) (k + 2))) (K.mul (Rk K x (M + 1 + 1) (k + 1)) (Rk K x (M + 1 + 1) (k + 1)))
  apply A1.le_of_sub_nn K O
  exact A1.nn_of_eq K O _ _ cb (by lib_ring)

end RLc

#print axioms RLc.minor_zz
#print axioms RLc.mzz
#print axioms RLc.r_lc
