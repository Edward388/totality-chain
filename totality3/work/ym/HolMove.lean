/-
  ym/HolMove — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47c-2): moving the two ends of the power of a kernel with the
  time links summed.
  A path γ of displacements is applied from the right, step by step.  Each step costs a factor κ (ym/MoveLocal).
    kk          κ^(n+1)
    shift       **V^T(x,y)² ≤ κ^T V^T(x γ_0, y γ_T) V^T(x γ_0⁻¹, y γ_T⁻¹)**; the invariance of the sum is used only for the functions which occur,
                so it applies to polynomials (ym/PathShift asks for all functions)
    lift        **the same for W^T, W the kernel averaged over the transformations τ_h**, when for every h the path goes from a to g turned
                by h
    hs          so the sums of the squares of the blocks satisfy D² ≤ κ^(2T) h h₂, the first inequality of ym/FibMove, for every sum over
                pairs of end points (Cauchy and Schwarz)
  Over every ordered commutative ring with Rt.  Lean 4 core only, no axioms.
-/
import ym.GaugeMid

namespace HolMove

open YMChain QBinom UVRec GaussSum CellLoss PathShift GroupMv PairCube CubeMono PolyInv
open GaugeProj (W)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- κ^(n+1) -/
def kk (κ : R) : Nat → R
  | 0 => κ
  | n + 1 => K.mul κ (kk κ n)
theorem kk_nn (κ : R) (κ0 : O.le K.zero κ) : ∀ n, O.le K.zero (kk K κ n)
  | 0 => κ0
  | n + 1 => O.mul_nonneg _ _ κ0 (kk_nn κ κ0 n)

/-- Cauchy and Schwarz with a constant on the right -/
theorem cs_r (rt : Rt K O) (h1 : O.le K.zero K.one) {A : Type} (C : R) (c0 : O.le K.zero C) (g a b : A → R) (g0 : ∀ z, O.le K.zero (g z)) (a0 : ∀ z, O.le K.zero (a z)) (b0 : ∀ z, O.le K.zero (b z))
    (h : ∀ z, O.le (K.mul (g z) (g z)) (K.mul C (K.mul (a z) (b z)))) (l : List A) : O.le (K.mul (sm K g l) (sm K g l)) (K.mul C (K.mul (sm K a l) (sm K b l))) := by
  have q := cs_ab K O rt K.one h1 g (fun z => K.mul C (a z)) b g0 (fun z => O.mul_nonneg _ _ c0 (a0 z)) b0 (fun z => by
    refine of_cert K O _ _ _ (to_sub K O _ _ (h z)) ?_
    show K.add (K.mul (K.mul C (a z)) (b z)) _ = _
    generalize a z = x
    generalize b z = y
    generalize g z = u
    lib_ring) l
  rw [sm_sc] at q
  refine of_cert K O _ _ _ (to_sub K O _ _ q) ?_
  generalize sm K g l = x
  generalize sm K a l = y
  generalize sm K b l = z
  lib_ring

section
variable {A H : Type} (G : Gp A) (w : A → R) (l : List A) (V : A → A → R)

/-- **moving a path to both sides** -/
theorem shift (rt : Rt K O) (h1 : O.le K.zero K.one) (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y)) (κ : R) (κ0 : O.le K.zero κ)
    (hR : ∀ n x y, Ri K G w l (fun z => K.mul (V x z) (pow K w V l n z y))) (γ : Nat → A)
    (h : ∀ t x y, O.le (K.mul (V x y) (V x y)) (K.mul κ (K.mul (V (G.mu x (γ t)) (G.mu y (γ (t + 1)))) (V (G.mu x (G.iv (γ t))) (G.mu y (G.iv (γ (t + 1)))))))) : ∀ n t x y,
    O.le (K.mul (pow K w V l n x y) (pow K w V l n x y))
      (K.mul (kk K κ n) (K.mul (pow K w V l n (G.mu x (γ t)) (G.mu y (γ (t + n + 1)))) (pow K w V l n (G.mu x (G.iv (γ t))) (G.mu y (G.iv (γ (t + n + 1)))))))
  | 0, t, x, y => h t x y
  | n + 1, t, x, y => by
    have j : t + (n + 1) + 1 = t + 1 + n + 1 := by lib_nat
    rw [j]
    have ea : pow K w V l (n + 1) (G.mu x (γ t)) (G.mu y (γ (t + 1 + n + 1))) =
        sm K (fun z => K.mul (w z) (K.mul (V (G.mu x (γ t)) (G.mu z (γ (t + 1)))) (pow K w V l n (G.mu z (γ (t + 1))) (G.mu y (γ (t + 1 + n + 1)))))) l :=
      (hR n (G.mu x (γ t)) (G.mu y (γ (t + 1 + n + 1))) (γ (t + 1))).symm
    have eb : pow K w V l (n + 1) (G.mu x (G.iv (γ t))) (G.mu y (G.iv (γ (t + 1 + n + 1)))) =
        sm K (fun z => K.mul (w z) (K.mul (V (G.mu x (G.iv (γ t))) (G.mu z (G.iv (γ (t + 1))))) (pow K w V l n (G.mu z (G.iv (γ (t + 1)))) (G.mu y (G.iv (γ (t + 1 + n + 1))))))) l :=
      (hR n (G.mu x (G.iv (γ t))) (G.mu y (G.iv (γ (t + 1 + n + 1)))) (G.iv (γ (t + 1)))).symm
    rw [ea, eb]
    have Q := pow_nn K O w V l w0 V0 n
    refine cs_r K O rt h1 (kk K κ (n + 1)) (kk_nn K O κ κ0 (n + 1)) (fun z => K.mul (w z) (K.mul (V x z) (pow K w V l n z y))) _ _
      (fun z => O.mul_nonneg _ _ (w0 z) (O.mul_nonneg _ _ (V0 _ _) (Q _ _))) (fun z => O.mul_nonneg _ _ (w0 z) (O.mul_nonneg _ _ (V0 _ _) (Q _ _)))
      (fun z => O.mul_nonneg _ _ (w0 z) (O.mul_nonneg _ _ (V0 _ _) (Q _ _))) (fun z => ?_) l
    have s := h t x z
    have i := shift rt h1 w0 V0 κ κ0 hR γ h n (t + 1) z y
    have p1 := O.mul_nonneg _ _ (kk_nn K O κ κ0 n) (O.mul_nonneg _ _ (Q (G.mu z (γ (t + 1))) (G.mu y (γ (t + 1 + n + 1)))) (Q (G.mu z (G.iv (γ (t + 1)))) (G.mu y (G.iv (γ (t + 1 + n + 1))))))
    show O.le _ (K.mul (K.mul κ (kk K κ n)) _)
    generalize pow K w V l n z y = m at i ⊢
    generalize pow K w V l n (G.mu z (γ (t + 1))) (G.mu y (γ (t + 1 + n + 1))) = ma at i p1 ⊢
    generalize pow K w V l n (G.mu z (G.iv (γ (t + 1)))) (G.mu y (G.iv (γ (t + 1 + n + 1)))) = mb at i p1 ⊢
    generalize V (G.mu x (γ t)) (G.mu z (γ (t + 1))) = va at s ⊢
    generalize V (G.mu x (G.iv (γ t))) (G.mu z (G.iv (γ (t + 1)))) = vb at s ⊢
    generalize kk K κ n = k at i p1 ⊢
    refine of_cert K O _ _ _ (O.mul_nonneg _ _ (TwistGap.sq0 K O (w z)) (nn_add K O _ _ (O.mul_nonneg _ _ (to_sub K O _ _ s) p1) (O.mul_nonneg _ _ (TwistGap.sq0 K O (V x z)) (to_sub K O _ _ i)))) ?_
    generalize V x z = v
    generalize w z = u
    lib_ring

variable (u : H → R) (m : List H) (τ : H → A → A) (cj : H → A → A) (tc : ∀ h x g, G.mu (τ h x) (cj h g) = τ h (G.mu x g)) (ci : ∀ h g, G.iv (cj h g) = cj h (G.iv g))

include tc ci in
/-- **the kernel with the time links summed** -/
theorem lift (rt : Rt K O) (h1 : O.le K.zero K.one) (w0 : ∀ z, O.le K.zero (w z)) (u0 : ∀ h, O.le K.zero (u h)) (V0 : ∀ x y, O.le K.zero (V x y)) (κ : R) (κ0 : O.le K.zero κ)
    (hR : ∀ n x y, Ri K G w l (fun z => K.mul (V x z) (pow K w V l n z y))) (n : Nat)
    (pr : ∀ x y, pow K w (W K u m V τ) l n x y = I K u m (fun h => pow K w V l n x (τ h y)))
    (a g : A) (γ : H → Nat → A) (γ0 : ∀ h, γ h 0 = a) (γT : ∀ h, γ h (0 + n + 1) = cj h g)
    (hs : ∀ h t x y, O.le (K.mul (V x y) (V x y)) (K.mul κ (K.mul (V (G.mu x (γ h t)) (G.mu y (γ h (t + 1)))) (V (G.mu x (G.iv (γ h t))) (G.mu y (G.iv (γ h (t + 1)))))))) (x y : A) :
    O.le (K.mul (pow K w (W K u m V τ) l n x y) (pow K w (W K u m V τ) l n x y))
      (K.mul (kk K κ n) (K.mul (pow K w (W K u m V τ) l n (G.mu x a) (G.mu y g)) (pow K w (W K u m V τ) l n (G.mu x (G.iv a)) (G.mu y (G.iv g))))) := by
  have Q := pow_nn K O w V l w0 V0 n
  rw [pr, pr, pr]
  refine cs_r K O rt h1 (kk K κ n) (kk_nn K O κ κ0 n) (fun h => K.mul (u h) (pow K w V l n x (τ h y))) _ _ (fun h => O.mul_nonneg _ _ (u0 h) (Q _ _))
    (fun h => O.mul_nonneg _ _ (u0 h) (Q _ _)) (fun h => O.mul_nonneg _ _ (u0 h) (Q _ _)) (fun h => ?_) m
  have s := shift K O G w l V rt h1 w0 V0 κ κ0 hR (γ h) (hs h) n 0 x (τ h y)
  rw [γ0 h, γT h, ci, tc, tc] at s
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ (TwistGap.sq0 K O (u h)) (to_sub K O _ _ s)) ?_
  generalize pow K w V l n x (τ h y) = p
  generalize pow K w V l n (G.mu x a) (τ h (G.mu y g)) = p1
  generalize pow K w V l n (G.mu x (G.iv a)) (τ h (G.mu y (G.iv g))) = p2
  generalize kk K κ n = k
  generalize u h = v
  lib_ring
end

/-- **sums of squares** -/
theorem hs {B : Type} (rt : Rt K O) (h1 : O.le K.zero K.one) (ν : B → R) (n0 : ∀ i, O.le K.zero (ν i)) (k : R) (k0 : O.le K.zero k) (f f1 f2 : B → R)
    (f0 : ∀ i, O.le K.zero (f i)) (f10 : ∀ i, O.le K.zero (f1 i)) (f20 : ∀ i, O.le K.zero (f2 i))
    (h : ∀ i, O.le (K.mul (f i) (f i)) (K.mul k (K.mul (f1 i) (f2 i)))) (L : List B) :
    O.le (K.mul (sm K (fun i => K.mul (ν i) (K.mul (f i) (f i))) L) (sm K (fun i => K.mul (ν i) (K.mul (f i) (f i))) L))
      (K.mul (K.mul k k) (K.mul (sm K (fun i => K.mul (ν i) (K.mul (f1 i) (f1 i))) L) (sm K (fun i => K.mul (ν i) (K.mul (f2 i) (f2 i))) L))) := by
  refine cs_r K O rt h1 (K.mul k k) (O.mul_nonneg _ _ k0 k0) _ _ _ (fun i => O.mul_nonneg _ _ (n0 i) (TwistGap.sq0 K O _)) (fun i => O.mul_nonneg _ _ (n0 i) (TwistGap.sq0 K O _))
    (fun i => O.mul_nonneg _ _ (n0 i) (TwistGap.sq0 K O _)) (fun i => ?_) L
  have a := O.mul_nonneg _ _ k0 (O.mul_nonneg _ _ (f10 i) (f20 i))
  have b := to_sub K O _ _ (PlaqMove.mul_sq K O _ _ _ _ (TwistGap.sq0 K O (f i)) a (h i) (h i))
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ (TwistGap.sq0 K O (ν i)) b) ?_
  generalize f i = x
  generalize f1 i = y
  generalize f2 i = z
  generalize ν i = v
  lib_ring

end HolMove

#print axioms HolMove.shift
#print axioms HolMove.lift
#print axioms HolMove.hs
