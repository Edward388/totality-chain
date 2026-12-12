/-
  ym/A1 — T45, G50: (A) at n = 1 for every length. For a v-monotone list X (any length ≥ 2) the bond-moving product
  c = X·X satisfies 9 c₁ c₃ ≤ 8 c₂², i.e. a₂² ≥ a₁ a₃ for a_n = c_n/(n+1).
  Proof: with S⁻¹ = CgWindow.Zs, χ₁x = c1v, ψ₂x = p2v (reflected CG rows),
    8c₂² − 9c₁c₃ = 8·CB(S⁻³x, S⁻²x; S⁻¹x, x) + 4·CB(S⁻³x, S⁻¹χ₁x; S⁻¹x, x) + 4·CB(S⁻²x, S⁻²χ₁x; x, S⁻¹x)
                   + 8·CB(x, S⁻¹x; S⁻¹χ₁x, S⁻¹ψ₂x)
  (CB = 2×2 Cauchy–Binet value, CauchyBinet2), an identity in R₀..R₃, x₀, x₁ (A1Ip, A1C); every integrand is a
  product of two minors of the same sign, each a nonnegative combination of window atoms D = Window.Dl (Zs x).
  Lean 4 core only, no axioms.
-/
import ym.A1C
import ym.CauchyBinet2
import ym.RingZ

namespace A1

open YMChain QBinom CgWindow HeatPair A1Ip MigdalCone

variable {R : Type} (K : DetChain.CRing R)

section ident

variable (x : Nat → R) (L : Nat) (hz : ∀ t, L ≤ t → x t = K.zero)

/-- CB(u,v;u',v') = ⟨u,u'⟩⟨v,v'⟩ − ⟨u,v'⟩⟨v,u'⟩ over [0, L+4) -/
def CB (u v u' v' : Nat → R) : R :=
  K.add (K.mul (ip K u u' (L + 4)) (ip K v v' (L + 4))) (K.neg (K.mul (ip K u v' (L + 4)) (ip K v u' (L + 4))))

include hz in
theorem ident :
    K.add (K.mul (LibRing.castN K 8)
        (K.mul (K.add (K.add (Rk K x L 2) (Rk K x L 2)) (K.add (Rk K x L 0) (K.neg (K.mul (x 0) (x 0)))))
          (K.add (K.add (Rk K x L 2) (Rk K x L 2)) (K.add (Rk K x L 0) (K.neg (K.mul (x 0) (x 0)))))))
      (K.neg (K.mul (LibRing.castN K 9) (K.mul (K.add (Rk K x L 1) (Rk K x L 1))
        (K.add (K.add (Rk K x L 3) (Rk K x L 3)) (K.add (K.add (Rk K x L 1) (Rk K x L 1)) (K.neg (K.add (K.mul (x 0) (x 1)) (K.mul (x 0) (x 1)))))))))
    = K.add (K.add (K.mul (LibRing.castN K 8) (CB K L (Zs K (Zs K (Zs K x))) (Zs K (Zs K x)) (Zs K x) x))
        (K.mul (LibRing.castN K 4) (CB K L (Zs K (Zs K (Zs K x))) (Zs K (c1v K x)) (Zs K x) x)))
      (K.add (K.mul (LibRing.castN K 4) (CB K L (Zs K (Zs K x)) (Zs K (Zs K (c1v K x))) x (Zs K x)))
        (K.mul (LibRing.castN K 8) (CB K L x (Zs K x) (Zs K (c1v K x)) (Zs K (p2v K x))))) := by
  unfold CB
  rw [e1 K x L hz, e2 K x L hz, e3 K x L hz, e4 K x L hz, e5 K x L hz, e6 K x L hz]
  rw [e8 K x L hz, e7 K x L hz, ip_comm K x (Zs K (c1v K x)), e5 K x L hz, e11 K x L hz, e10 K x L hz, e9 K x L hz]
  ring_z

end ident

section signs

variable (O : ORing K) (x : Nat → R)
  (hY : ∀ j, O.le K.zero (Zs K x j))
  (hT : ∀ a w, O.le K.zero (K.add (K.mul (Zs K x (a + 1)) (Zs K x (a + w))) (K.neg (K.mul (Zs K x a) (Zs K x (a + w + 1))))))
  (hD : ∀ a k, O.le K.zero (Window.Dl K (Zs K x) a (a + k)))

theorem nn_neg (a : R) (h : O.le K.zero (K.neg a)) : O.le a K.zero := by
  have := O.add_le_add _ _ _ _ h (O.le_refl a)
  rw [show K.add (K.neg a) a = K.zero by lib_ring, show K.add K.zero a = a by lib_ring] at this; exact this

theorem prod_np (a b : R) (ha : O.le a K.zero) (hb : O.le b K.zero) : O.le K.zero (K.mul a b) := by
  have h1 : O.le K.zero (K.neg a) := by
    have := O.add_le_add _ _ _ _ ha (O.le_refl (K.neg a)); rw [show K.add a (K.neg a) = K.zero by lib_ring, show K.add K.zero (K.neg a) = K.neg a by lib_ring] at this; exact this
  have h2 : O.le K.zero (K.neg b) := by
    have := O.add_le_add _ _ _ _ hb (O.le_refl (K.neg b)); rw [show K.add b (K.neg b) = K.zero by lib_ring, show K.add K.zero (K.neg b) = K.neg b by lib_ring] at this; exact this
  have := O.mul_nonneg _ _ h1 h2
  rw [show K.mul (K.neg a) (K.neg b) = K.mul a b by lib_ring] at this; exact this

theorem neg_nn (a : R) (h : O.le K.zero a) : O.le (K.neg a) K.zero := by
  apply nn_neg K O; rw [show K.neg (K.neg a) = a by lib_ring]; exact h

include hT in
/-- (s1) minor(S⁻¹x, x)(i, i+w+1) = −T(i, w+1) ≤ 0 -/
theorem s1 (i w : Nat) : O.le (Lagrange.minor K (Zs K x) x i (i + w + 1)) K.zero := by
  apply nn_neg K O
  have := hT i (w + 1)
  unfold Lagrange.minor
  rw [show K.neg (K.add (K.mul (Zs K x i) (x (i + w + 1))) (K.neg (K.mul (Zs K x (i + w + 1)) (x i))))
      = K.add (K.mul (Zs K x (i + 1)) (Zs K x (i + (w + 1)))) (K.neg (K.mul (Zs K x i) (Zs K x (i + (w + 1) + 1)))) by
    show _ = K.add (K.mul (x i) (Zs K x (i + w + 1))) (K.neg (K.mul (Zs K x i) (x (i + w + 1)))); lib_ring]
  exact this

include hT in
/-- (s2) minor(S⁻³x, S⁻²x)(i, i+w+1) ≤ 0 -/
theorem s2 (i w : Nat) : O.le (Lagrange.minor K (Zs K (Zs K (Zs K x))) (Zs K (Zs K x)) i (i + w + 1)) K.zero := by
  cases i with
  | zero =>
    show O.le (K.add (K.mul K.zero (Zs K (Zs K x) (0 + w + 1))) (K.neg (K.mul (Zs K (Zs K (Zs K x)) (0 + w + 1)) K.zero))) K.zero
    rw [show K.add (K.mul K.zero (Zs K (Zs K x) (0 + w + 1))) (K.neg (K.mul (Zs K (Zs K (Zs K x)) (0 + w + 1)) K.zero)) = K.zero by lib_ring]
    exact O.le_refl _
  | succ i =>
    cases i with
    | zero =>
      show O.le (K.add (K.mul K.zero (Zs K (Zs K x) (1 + w + 1))) (K.neg (K.mul (Zs K (Zs K (Zs K x)) (1 + w + 1)) K.zero))) K.zero
      rw [show K.add (K.mul K.zero (Zs K (Zs K x) (1 + w + 1))) (K.neg (K.mul (Zs K (Zs K (Zs K x)) (1 + w + 1)) K.zero)) = K.zero by lib_ring]
      exact O.le_refl _
    | succ a =>
      apply nn_neg K O
      have := hT a (w + 1)
      unfold Lagrange.minor
      rw [show a + 1 + 1 + w + 1 = a + w + 1 + 1 + 1 by lib_nat]
      show O.le K.zero (K.neg (K.add (K.mul (Zs K x a) (Zs K x (a + w + 1 + 1))) (K.neg (K.mul (Zs K x (a + w + 1)) (Zs K x (a + 1))))))
      rw [show a + (w + 1) = a + w + 1 by lib_nat] at this
      rw [show K.neg (K.add (K.mul (Zs K x a) (Zs K x (a + w + 1 + 1))) (K.neg (K.mul (Zs K x (a + w + 1)) (Zs K x (a + 1)))))
          = K.add (K.mul (Zs K x (a + 1)) (Zs K x (a + w + 1))) (K.neg (K.mul (Zs K x a) (Zs K x (a + w + 1 + 1)))) by lib_ring]
      exact this

include hT in
theorem Tn (a W n0 n1 n2 n3 : Nat) (e0 : a = n0) (e1 : a + 1 = n1) (e2 : a + W = n2) (e3 : a + W + 1 = n3) :
    O.le K.zero (K.add (K.mul (Zs K x n1) (Zs K x n2)) (K.neg (K.mul (Zs K x n0) (Zs K x n3)))) := by
  rw [← e0, ← e1, ← e2, ← e3]; exact hT a W

theorem le_of_neg_sum (m t : R) (ht : O.le K.zero t) (h : m = K.neg t) : O.le m K.zero := by
  rw [h]; exact neg_nn K O t ht

theorem nn_add (a b : R) (ha : O.le K.zero a) (hb : O.le K.zero b) : O.le K.zero (K.add a b) := by
  have := O.add_le_add _ _ _ _ ha hb; rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this

include hY in
theorem zs_nn (j : Nat) : O.le K.zero (Zs K (Zs K x) j) := by
  cases j with
  | zero => exact O.le_refl _
  | succ j => exact hY j

include hY in
theorem zzs_nn (j : Nat) : O.le K.zero (Zs K (Zs K (Zs K x)) j) := by
  cases j with
  | zero => exact O.le_refl _
  | succ j => exact zs_nn K O x hY j

include hT hY in
/-- (s3) minor(S⁻³x, S⁻¹χ₁x)(i, i+w+1) ≤ 0 -/
theorem s3 (i w : Nat) : O.le (Lagrange.minor K (Zs K (Zs K (Zs K x))) (Zs K (c1v K x)) i (i + w + 1)) K.zero := by
  cases i with
  | zero =>
    show O.le (K.add (K.mul K.zero (Zs K (c1v K x) (0 + w + 1))) (K.neg (K.mul (Zs K (Zs K (Zs K x)) (0 + w + 1)) K.zero))) K.zero
    rw [show K.add (K.mul K.zero (Zs K (c1v K x) (0 + w + 1))) (K.neg (K.mul (Zs K (Zs K (Zs K x)) (0 + w + 1)) K.zero)) = K.zero by lib_ring]
    exact O.le_refl _
  | succ i =>
    cases i with
    | zero =>
      show O.le (K.add (K.mul K.zero (Zs K (c1v K x) (1 + w + 1))) (K.neg (K.mul (Zs K (Zs K (Zs K x)) (1 + w + 1)) (K.add (Zs K x 0) (Zs K x 2))))) K.zero
      apply le_of_neg_sum K O _ (K.mul (Zs K (Zs K (Zs K x)) (1 + w + 1)) (K.add (Zs K x 0) (Zs K x 2)))
        (O.mul_nonneg _ _ (zzs_nn K O x hY _) (nn_add K O _ _ (hY 0) (hY 2)))
      lib_ring
    | succ a =>
      unfold Lagrange.minor
      rw [show a + 1 + 1 + w + 1 = a + w + 2 + 1 by lib_nat]
      show O.le (K.add (K.mul (Zs K x a) (K.add (Zs K x (a + w + 2)) (Zs K x (a + w + 4))))
        (K.neg (K.mul (Zs K x (a + w + 1)) (K.add (Zs K x (a + 1)) (Zs K x (a + 3)))))) K.zero
      cases w with
      | zero =>
        have t1 := Tn K O x hT a 1 a (a + 1) (a + 0 + 1) (a + 0 + 2) rfl rfl (by lib_nat) (by lib_nat)
        have t2 := Tn K O x hT a 3 a (a + 1) (a + 3) (a + 0 + 4) rfl rfl rfl (by lib_nat)
        apply le_of_neg_sum K O _ _ (nn_add K O _ _ t1 t2)
        rw [show a + 0 + 1 = a + 1 by lib_nat]; lib_ring
      | succ w =>
        cases w with
        | zero =>
          have t1 := Tn K O x hT a 2 a (a + 1) (a + (0 + 1) + 1) (a + (0 + 1) + 2) rfl rfl (by lib_nat) (by lib_nat)
          have t2 := Tn K O x hT a 4 a (a + 1) (a + 3 + 1) (a + (0 + 1) + 4) rfl rfl (by lib_nat) (by lib_nat)
          have t3 := Tn K O x hT (a + 1) 2 (a + 1) (a + 1 + 1) (a + 3) (a + (0 + 1) + 3) rfl rfl (by lib_nat) (by lib_nat)
          apply le_of_neg_sum K O _ _ (nn_add K O _ _ (nn_add K O _ _ t1 t2) t3)
          rw [show a + (0 + 1) + 1 = a + 2 by lib_nat, show a + (0 + 1) + 2 = a + 3 by lib_nat, show a + (0 + 1) + 4 = a + 5 by lib_nat,
            show a + 3 + 1 = a + 4 by lib_nat, show a + 1 + 1 = a + 2 by lib_nat, show a + (0 + 1) + 3 = a + 4 by lib_nat]
          lib_ring
        | succ w =>
          have t1 := Tn K O x hT a (w + 3) a (a + 1) (a + (w + 1 + 1) + 1) (a + (w + 1 + 1) + 2) rfl rfl (by lib_nat) (by lib_nat)
          have t2 := Tn K O x hT a (w + 5) a (a + 1) (a + (w + 1 + 1) + 3) (a + (w + 1 + 1) + 4) rfl rfl (by lib_nat) (by lib_nat)
          have t3 := Tn K O x hT (a + 1) (w + 3) (a + 1) (a + 2) (a + (w + 1 + 1) + 2) (a + (w + 1 + 1) + 3) rfl rfl (by lib_nat) (by lib_nat)
          have t4 := Tn K O x hT (a + 2) (w + 1) (a + 2) (a + 3) (a + (w + 1 + 1) + 1) (a + (w + 1 + 1) + 2) rfl rfl (by lib_nat) (by lib_nat)
          apply le_of_neg_sum K O _ _ (nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ t1 t2) t3) t4)
          lib_ring

include hD in
theorem Dn (p k n0 n1 n2 m0 m1 m2 : Nat) (e0 : p = n0) (e1 : p + 1 = n1) (e2 : p + 2 = n2)
    (f0 : p + k = m0) (f1 : p + k + 1 = m1) (f2 : p + k + 2 = m2) :
    O.le K.zero (K.add (K.mul (K.add (Zs K x m0) (Zs K x m2)) (Zs K x n1)) (K.neg (K.mul (K.add (Zs K x n0) (Zs K x n2)) (Zs K x m1)))) := by
  rw [← e0, ← e1, ← e2, ← f0, ← f1, ← f2]; exact hD p k

include hD in
/-- (s4) minor(S⁻²x, S⁻²χ₁x)(i, i+w+1) = D ≥ 0 -/
theorem s4 (i w : Nat) : O.le K.zero (Lagrange.minor K (Zs K (Zs K x)) (Zs K (Zs K (c1v K x))) i (i + w + 1)) := by
  cases i with
  | zero =>
    show O.le K.zero (K.add (K.mul K.zero (Zs K (Zs K (c1v K x)) (0 + w + 1))) (K.neg (K.mul (Zs K (Zs K x) (0 + w + 1)) K.zero)))
    rw [show K.add (K.mul K.zero (Zs K (Zs K (c1v K x)) (0 + w + 1))) (K.neg (K.mul (Zs K (Zs K x) (0 + w + 1)) K.zero)) = K.zero by lib_ring]
    exact O.le_refl _
  | succ i =>
    cases i with
    | zero =>
      show O.le K.zero (K.add (K.mul K.zero (Zs K (Zs K (c1v K x)) (1 + w + 1))) (K.neg (K.mul (Zs K (Zs K x) (1 + w + 1)) K.zero)))
      rw [show K.add (K.mul K.zero (Zs K (Zs K (c1v K x)) (1 + w + 1))) (K.neg (K.mul (Zs K (Zs K x) (1 + w + 1)) K.zero)) = K.zero by lib_ring]
      exact O.le_refl _
    | succ a =>
      unfold Lagrange.minor
      rw [show a + 1 + 1 + w + 1 = a + w + 1 + 1 + 1 by lib_nat]
      show O.le K.zero (K.add (K.mul (Zs K x (a + 1)) (K.add (Zs K x (a + w + 1)) (Zs K x (a + w + 1 + 2))))
        (K.neg (K.mul (Zs K x (a + w + 1 + 1)) (K.add (Zs K x a) (Zs K x (a + 2))))))
      have d := Dn K O x hD a (w + 1) a (a + 1) (a + 2) (a + w + 1) (a + w + 1 + 1) (a + w + 1 + 2) rfl rfl rfl (by lib_nat) (by lib_nat) (by lib_nat)
      rw [show K.add (K.mul (Zs K x (a + 1)) (K.add (Zs K x (a + w + 1)) (Zs K x (a + w + 1 + 2))))
          (K.neg (K.mul (Zs K x (a + w + 1 + 1)) (K.add (Zs K x a) (Zs K x (a + 2)))))
        = K.add (K.mul (K.add (Zs K x (a + w + 1)) (Zs K x (a + w + 1 + 2))) (Zs K x (a + 1)))
          (K.neg (K.mul (K.add (Zs K x a) (Zs K x (a + 2))) (Zs K x (a + w + 1 + 1)))) by lib_ring]
      exact d

theorem nn_of_eq (a b : R) (hb : O.le K.zero b) (h : b = a) : O.le K.zero a := h ▸ hb

include hD in
/-- (s5) minor(S⁻¹χ₁x, S⁻¹ψ₂x)(i, i+w+1) ≥ 0: a sum of five window atoms -/
theorem s5 (i w : Nat) : O.le K.zero (Lagrange.minor K (Zs K (c1v K x)) (Zs K (p2v K x)) i (i + w + 1)) := by
  cases i with
  | zero =>
    show O.le K.zero (K.add (K.mul K.zero (Zs K (p2v K x) (0 + w + 1))) (K.neg (K.mul (Zs K (c1v K x) (0 + w + 1)) K.zero)))
    exact nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
  | succ a =>
    unfold Lagrange.minor
    cases a with
    | zero =>
      rw [show 0 + 1 + w + 1 = w + 1 + 1 by lib_nat]
      cases w with
      | zero =>
        show O.le K.zero (K.add (K.mul (K.add K.zero (Zs K x 2)) (K.add (K.add K.zero (Zs K x 2)) (Zs K x 4)))
          (K.neg (K.mul (K.add (Zs K x 1) (Zs K x 3)) (Zs K x 3))))
        have d := Dn K O x hD 1 1 1 2 3 2 3 4 rfl rfl rfl rfl rfl rfl
        exact nn_of_eq K O _ _ d (by lib_ring)
      | succ w =>
        rw [show w + 1 + 1 + 1 = w + 2 + 1 by lib_nat]
        show O.le K.zero (K.add (K.mul (K.add K.zero (Zs K x 2)) (K.add (K.add (Zs K x (w + 1)) (Zs K x (w + 3))) (Zs K x (w + 5))))
          (K.neg (K.mul (K.add (Zs K x (w + 2)) (Zs K x (w + 4))) (Zs K x 3))))
        have d1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (w + 2)) (Zs K x (w + 4))) (Zs K x 1)) (K.neg (K.mul (K.add K.zero (Zs K x 2)) (Zs K x (w + 3))))) :=
          Dn K O x hD 0 (w + 2) 0 1 2 (w + 2) (w + 3) (w + 4) rfl rfl rfl (by lib_nat) (by lib_nat) (by lib_nat)
        have d2 := Dn K O x hD 1 w 1 2 3 (w + 1) (w + 2) (w + 3) rfl rfl rfl (by lib_nat) (by lib_nat) (by lib_nat)
        have d3 := Dn K O x hD 1 (w + 2) 1 2 3 (w + 3) (w + 4) (w + 5) rfl rfl rfl (by lib_nat) (by lib_nat) (by lib_nat)
        exact nn_of_eq K O _ _ (nn_add K O _ _ (nn_add K O _ _ d1 d2) d3) (by lib_ring)
    | succ a =>
      rw [show a + 1 + 1 + w + 1 = a + w + 2 + 1 by lib_nat]
      show O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 1)) (Zs K x (a + 3)))
          (K.add (K.add (Zs K x (a + w + 1)) (Zs K x (a + w + 3))) (Zs K x (a + w + 5))))
        (K.neg (K.mul (K.add (Zs K x (a + w + 2)) (Zs K x (a + w + 4))) (K.add (K.add (Zs K x a) (Zs K x (a + 2))) (Zs K x (a + 4))))))
      have d1 := Dn K O x hD a (w + 1) a (a + 1) (a + 2) (a + w + 1) (a + w + 2) (a + w + 3) rfl rfl rfl (by lib_nat) (by lib_nat) (by lib_nat)
      have d2 := Dn K O x hD a (w + 3) a (a + 1) (a + 2) (a + w + 3) (a + w + 4) (a + w + 5) rfl rfl rfl (by lib_nat) (by lib_nat) (by lib_nat)
      have d5 := Dn K O x hD (a + 2) (w + 1) (a + 2) (a + 3) (a + 4) (a + w + 3) (a + w + 4) (a + w + 5) rfl rfl rfl (by lib_nat) (by lib_nat) (by lib_nat)
      cases w with
      | zero =>
        show O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 1)) (Zs K x (a + 3)))
            (K.add (K.add (Zs K x (a + 1)) (Zs K x (a + 3))) (Zs K x (a + 5))))
          (K.neg (K.mul (K.add (Zs K x (a + 2)) (Zs K x (a + 4))) (K.add (K.add (Zs K x a) (Zs K x (a + 2))) (Zs K x (a + 4))))))
        have e1 := Dn K O x hD a 1 a (a + 1) (a + 2) (a + 1) (a + 2) (a + 3) rfl rfl rfl rfl rfl rfl
        have e2 := Dn K O x hD a 3 a (a + 1) (a + 2) (a + 3) (a + 4) (a + 5) rfl rfl rfl rfl rfl rfl
        have e5 := Dn K O x hD (a + 2) 1 (a + 2) (a + 3) (a + 4) (a + 3) (a + 4) (a + 5) rfl rfl rfl (by lib_nat) (by lib_nat) (by lib_nat)
        exact nn_of_eq K O _ _ (nn_add K O _ _ (nn_add K O _ _ e1 e2) e5) (by lib_ring)
      | succ w =>
        have d3 := Dn K O x hD (a + 1) (w + 2) (a + 1) (a + 2) (a + 3) (a + (w + 1) + 2) (a + (w + 1) + 3) (a + (w + 1) + 4) rfl (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
        have d4 := Dn K O x hD (a + 2) w (a + 2) (a + 3) (a + 4) (a + (w + 1) + 1) (a + (w + 1) + 2) (a + (w + 1) + 3) rfl rfl rfl (by lib_nat) (by lib_nat) (by lib_nat)
        exact nn_of_eq K O _ _ (nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ d1 d2) d3) d4) d5) (by lib_ring)

end signs

section final

variable (O : ORing K)

theorem le_of_sub_nn (a b : R) (h : O.le K.zero (K.add a (K.neg b))) : O.le b a := by
  have := O.add_le_add _ _ _ _ h (O.le_refl b)
  rw [show K.add K.zero b = b by lib_ring, show K.add (K.add a (K.neg b)) b = a by lib_ring] at this; exact this

theorem pos_mul (c v : R) (hc : O.le K.zero c) (hv : O.le K.zero v) : O.le K.zero (K.mul c v) := O.mul_nonneg _ _ hc hv

/-- integrand helper: i < j gives j = i + w + 1 -/
theorem split_lt (P : Nat → Nat → Prop) (h : ∀ i w, P i (i + w + 1)) : ∀ i j, i < j → P i j := by
  intro i j hij
  have ⟨w, hw⟩ := Nat.le.dest hij
  rw [← hw, show i + 1 + w = i + w + 1 by lib_nat]; exact h i w

/-- **(A) at n = 1 for every length**: a v-good X gives 9 c₁ c₃ ≤ 8 c₂² for c = X·X -/
theorem prod_lc1 (F : OField.OF K O) (h1 : O.le K.zero K.one) (X : List R) (hXg : L1Full.Good K O X) (M : Nat) (hX : X.length = M + 2) :
    O.le (K.mul (LibRing.castN K 9) (K.mul (cgc K X X 1) (cgc K X X 3)))
      (K.mul (LibRing.castN K 8) (K.mul (cgc K X X 2) (cgc K X X 2))) := by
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
  have m10 : ∀ i j, i < j → O.le K.zero (Lagrange.minor K x (Zs K x) i j) := split_lt _ (fun i w => by
    have := s1 K O x hT i w
    have e : Lagrange.minor K x (Zs K x) i (i + w + 1) = K.neg (Lagrange.minor K (Zs K x) x i (i + w + 1)) := by
      unfold Lagrange.minor; lib_ring
    rw [e]
    have := O.add_le_add _ _ _ _ this (O.le_refl (K.neg (Lagrange.minor K (Zs K x) x i (i + w + 1))))
    rw [show K.add (Lagrange.minor K (Zs K x) x i (i + w + 1)) (K.neg (Lagrange.minor K (Zs K x) x i (i + w + 1))) = K.zero by lib_ring,
      show K.add K.zero (K.neg (Lagrange.minor K (Zs K x) x i (i + w + 1))) = K.neg (Lagrange.minor K (Zs K x) x i (i + w + 1)) by lib_ring] at this
    exact this)
  have cb1 := CauchyBinet2.cb_nonneg K O (Zs K (Zs K (Zs K x))) (Zs K (Zs K x)) (Zs K x) x (M + 1 + 1 + 4)
    (split_lt _ (fun i w => prod_np K O _ _ (s2 K O x hT i w) (s1 K O x hT i w)))
  have cb2 := CauchyBinet2.cb_nonneg K O (Zs K (Zs K (Zs K x))) (Zs K (c1v K x)) (Zs K x) x (M + 1 + 1 + 4)
    (split_lt _ (fun i w => prod_np K O _ _ (s3 K O x hY hT i w) (s1 K O x hT i w)))
  have cb3 := CauchyBinet2.cb_nonneg K O (Zs K (Zs K x)) (Zs K (Zs K (c1v K x))) x (Zs K x) (M + 1 + 1 + 4)
    (split_lt _ (fun i w => O.mul_nonneg _ _ (s4 K O x hD i w) (m10 i (i + w + 1) (LibNatLe.le_of_eq_add (show i + w + 1 = i + 1 + w by lib_nat)))))
  have cb4 := CauchyBinet2.cb_nonneg K O x (Zs K x) (Zs K (c1v K x)) (Zs K (p2v K x)) (M + 1 + 1 + 4)
    (split_lt _ (fun i w => O.mul_nonneg _ _ (m10 i (i + w + 1) (LibNatLe.le_of_eq_add (show i + w + 1 = i + 1 + w by lib_nat))) (s5 K O x hD i w)))
  have id := ident K x (M + 1 + 1) hxz
  have tot : O.le K.zero (K.add (K.add (K.mul (LibRing.castN K 8) (CB K (M + 1 + 1) (Zs K (Zs K (Zs K x))) (Zs K (Zs K x)) (Zs K x) x))
        (K.mul (LibRing.castN K 4) (CB K (M + 1 + 1) (Zs K (Zs K (Zs K x))) (Zs K (c1v K x)) (Zs K x) x)))
      (K.add (K.mul (LibRing.castN K 4) (CB K (M + 1 + 1) (Zs K (Zs K x)) (Zs K (Zs K (c1v K x))) x (Zs K x)))
        (K.mul (LibRing.castN K 8) (CB K (M + 1 + 1) x (Zs K x) (Zs K (c1v K x)) (Zs K (p2v K x)))))) :=
    nn_add K O _ _ (nn_add K O _ _ (pos_mul K O _ _ (SU2CharExp.cN_nn K O h1 8) cb1) (pos_mul K O _ _ (SU2CharExp.cN_nn K O h1 4) cb2))
      (nn_add K O _ _ (pos_mul K O _ _ (SU2CharExp.cN_nn K O h1 4) cb3) (pos_mul K O _ _ (SU2CharExp.cN_nn K O h1 8) cb4))
  rw [← id] at tot
  apply le_of_sub_nn K O
  rw [A1C.c1eq K X (M + 1) hX, A1C.c2eq K X (M + 1) hX, A1C.c3eq K X (M + 1) hX]
  exact tot

end final

end A1

#print axioms A1.ident
#print axioms A1.s1
#print axioms A1.s2
#print axioms A1.s3
#print axioms A1.s4
#print axioms A1.s5
#print axioms A1.prod_lc1
#print axioms A1.nn_neg
#print axioms A1.prod_np
#print axioms A1.neg_nn
#print axioms A1.Tn
#print axioms A1.le_of_neg_sum
#print axioms A1.nn_add
#print axioms A1.zs_nn
#print axioms A1.zzs_nn
#print axioms A1.Dn
#print axioms A1.nn_of_eq
#print axioms A1.le_of_sub_nn
#print axioms A1.pos_mul
#print axioms A1.split_lt
