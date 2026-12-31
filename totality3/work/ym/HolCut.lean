/-
  ym/HolCut — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-6e): moving the two ends of the power of a cut kernel
  on a group, the form of HolMove.shift.
  A path γ of displacements is applied from the right; each step costs a factor κ.  The intermediate points carry a weight g ≥ 0 on the
  left and g' ≥ 0 on the right with g(z) ≤ g'(z γ_t) and g(z) ≤ g'(z γ_t⁻¹).
    shiftc    **V_g^T(x,y)² ≤ κ^T V_g'^T(x γ_0, y γ_T) V_g'^T(x γ_0⁻¹, y γ_T⁻¹)**; the invariance of the sum is asked only for the
              functions z ↦ g'(z) V(x,z) V_g'^n(z,y)
  Over every ordered commutative ring with Rt.  Lean 4 core only, no axioms.
-/
import ym.HolMove
import ym.LargeCut

namespace HolCut

open YMChain QBinom UVRec GaussSum CellLoss PathShift GroupMv PairCube CubeMono PolyInv
open HolMove (kk kk_nn cs_r)
open LargeCut (ws)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {A : Type} (G : Gp A) (w : A → R) (l : List A) (V : A → A → R)

/-- **moving a path of a cut kernel to both sides** -/
theorem shiftc (rt : Rt K O) (h1 : O.le K.zero K.one) (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y)) (κ : R) (κ0 : O.le K.zero κ)
    (g g' : A → R) (g0 : ∀ z, O.le K.zero (g z)) (g0' : ∀ z, O.le K.zero (g' z))
    (hR : ∀ n x y, Ri K G w l (fun z => K.mul (g' z) (K.mul (V x z) (pow K (ws K w g') V l n z y)))) (γ : Nat → A)
    (ga : ∀ t z, O.le (g z) (g' (G.mu z (γ t)))) (gb : ∀ t z, O.le (g z) (g' (G.mu z (G.iv (γ t)))))
    (h : ∀ t x y, O.le (K.mul (V x y) (V x y)) (K.mul κ (K.mul (V (G.mu x (γ t)) (G.mu y (γ (t + 1)))) (V (G.mu x (G.iv (γ t))) (G.mu y (G.iv (γ (t + 1)))))))) : ∀ n t x y,
    O.le (K.mul (pow K (ws K w g) V l n x y) (pow K (ws K w g) V l n x y))
      (K.mul (kk K κ n) (K.mul (pow K (ws K w g') V l n (G.mu x (γ t)) (G.mu y (γ (t + n + 1)))) (pow K (ws K w g') V l n (G.mu x (G.iv (γ t))) (G.mu y (G.iv (γ (t + n + 1)))))))
  | 0, t, x, y => h t x y
  | n + 1, t, x, y => by
    have j : t + (n + 1) + 1 = t + 1 + n + 1 := by lib_nat
    rw [j]
    have u0 : ∀ z, O.le K.zero (ws K w g z) := fun z => O.mul_nonneg _ _ (g0 z) (w0 z)
    have u0' : ∀ z, O.le K.zero (ws K w g' z) := fun z => O.mul_nonneg _ _ (g0' z) (w0 z)
    have P := pow_nn K O (ws K w g) V l u0 V0 n
    have P' := pow_nn K O (ws K w g') V l u0' V0 n
    have side : ∀ (q : A), (∀ z, O.le (g z) (g' (G.mu z q))) → ∀ X Y : A, O.le (sm K (fun z => K.mul (w z) (K.mul (g z) (K.mul (V X (G.mu z q)) (pow K (ws K w g') V l n (G.mu z q) Y)))) l) (pow K (ws K w g') V l (n + 1) X Y) := fun q gq X Y => by
      have s1 : O.le (sm K (fun z => K.mul (w z) (K.mul (g z) (K.mul (V X (G.mu z q)) (pow K (ws K w g') V l n (G.mu z q) Y)))) l)
          (sm K (fun z => K.mul (w z) (K.mul (g' (G.mu z q)) (K.mul (V X (G.mu z q)) (pow K (ws K w g') V l n (G.mu z q) Y)))) l) := sm_mo K O _ _ l (fun z _ => by
        refine of_cert K O _ _ _ (O.mul_nonneg _ _ (w0 z) (O.mul_nonneg _ _ (to_sub K O _ _ (gq z)) (O.mul_nonneg _ _ (V0 X (G.mu z q)) (P' (G.mu z q) Y)))) ?_
        generalize (pow K (ws K w g') V l n (G.mu z q) Y) = pp
        generalize V X (G.mu z q) = vv
        generalize g' (G.mu z q) = g2
        generalize g z = g1
        generalize w z = u
        lib_ring)
      have s2 : sm K (fun z => K.mul (w z) (K.mul (g' (G.mu z q)) (K.mul (V X (G.mu z q)) (pow K (ws K w g') V l n (G.mu z q) Y)))) l =
          sm K (fun z => K.mul (w z) (K.mul (g' z) (K.mul (V X z) (pow K (ws K w g') V l n z Y)))) l := hR n X Y q
      have s3 : O.le (sm K (fun z => K.mul (w z) (K.mul (g' z) (K.mul (V X z) (pow K (ws K w g') V l n z Y)))) l)
          (sm K (fun z => K.mul (ws K w g' z) (K.mul (V X z) (pow K (ws K w g') V l n z Y))) l) := sm_mo K O _ _ l (fun z _ => by
        refine of_cert K O _ _ _ (O.le_refl K.zero) ?_
        show K.add (K.mul (K.mul (g' z) (w z)) (K.mul (V X z) (pow K (ws K w g') V l n z Y))) (K.neg (K.mul (w z) (K.mul (g' z) (K.mul (V X z) (pow K (ws K w g') V l n z Y))))) = K.zero
        generalize (pow K (ws K w g') V l n z Y) = pp
        generalize V X z = vv
        generalize g' z = g2
        generalize w z = u
        lib_ring)
      rw [s2] at s1
      exact O.le_trans _ _ _ s1 s3
    have tw : ∀ z, O.le (K.mul ((fun z => K.mul (ws K w g z) (K.mul (V x z) (pow K (ws K w g) V l n z y))) z) ((fun z => K.mul (ws K w g z) (K.mul (V x z) (pow K (ws K w g) V l n z y))) z)) (K.mul (K.mul κ (kk K κ n)) (K.mul ((fun z => K.mul (w z) (K.mul (g z) (K.mul (V (G.mu x (γ t)) (G.mu z (γ (t + 1)))) (pow K (ws K w g') V l n (G.mu z (γ (t + 1))) (G.mu y (γ (t + 1 + n + 1))))))) z) ((fun z => K.mul (w z) (K.mul (g z) (K.mul (V (G.mu x (G.iv (γ t))) (G.mu z (G.iv (γ (t + 1))))) (pow K (ws K w g') V l n (G.mu z (G.iv (γ (t + 1)))) (G.mu y (G.iv (γ (t + 1 + n + 1)))))))) z))) := fun z => by
      have s := h t x z
      have i := shiftc rt h1 w0 V0 κ κ0 g g' g0 g0' hR γ ga gb h n (t + 1) z y
      have p1 := O.mul_nonneg _ _ (kk_nn K O κ κ0 n) (O.mul_nonneg _ _ (P' (G.mu z (γ (t + 1))) (G.mu y (γ (t + 1 + n + 1)))) (P' (G.mu z (G.iv (γ (t + 1)))) (G.mu y (G.iv (γ (t + 1 + n + 1))))))
      show O.le (K.mul (K.mul (K.mul (g z) (w z)) (K.mul (V x z) (pow K (ws K w g) V l n z y))) (K.mul (K.mul (g z) (w z)) (K.mul (V x z) (pow K (ws K w g) V l n z y))))
        (K.mul (K.mul κ (kk K κ n)) (K.mul (K.mul (w z) (K.mul (g z) (K.mul (V (G.mu x (γ t)) (G.mu z (γ (t + 1)))) (pow K (ws K w g') V l n (G.mu z (γ (t + 1))) (G.mu y (γ (t + 1 + n + 1))))))) (K.mul (w z) (K.mul (g z) (K.mul (V (G.mu x (G.iv (γ t))) (G.mu z (G.iv (γ (t + 1))))) (pow K (ws K w g') V l n (G.mu z (G.iv (γ (t + 1)))) (G.mu y (G.iv (γ (t + 1 + n + 1))))))))))
      generalize (pow K (ws K w g) V l n z y) = m at i ⊢
      generalize (pow K (ws K w g') V l n (G.mu z (γ (t + 1))) (G.mu y (γ (t + 1 + n + 1)))) = ma at i p1 ⊢
      generalize (pow K (ws K w g') V l n (G.mu z (G.iv (γ (t + 1)))) (G.mu y (G.iv (γ (t + 1 + n + 1))))) = mb at i p1 ⊢
      generalize V (G.mu x (γ t)) (G.mu z (γ (t + 1))) = va at s ⊢
      generalize V (G.mu x (G.iv (γ t))) (G.mu z (G.iv (γ (t + 1)))) = vb at s ⊢
      generalize kk K κ n = k at i p1 ⊢
      refine of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (TwistGap.sq0 K O (w z)) (TwistGap.sq0 K O (g z)))
        (nn_add K O _ _ (O.mul_nonneg _ _ (to_sub K O _ _ s) p1) (O.mul_nonneg _ _ (TwistGap.sq0 K O (V x z)) (to_sub K O _ _ i)))) ?_
      generalize V x z = v
      generalize w z = u
      generalize g z = gg
      lib_ring
    have a0 : ∀ z, O.le K.zero ((fun z => K.mul (w z) (K.mul (g z) (K.mul (V (G.mu x (γ t)) (G.mu z (γ (t + 1)))) (pow K (ws K w g') V l n (G.mu z (γ (t + 1))) (G.mu y (γ (t + 1 + n + 1))))))) z) := fun z => O.mul_nonneg _ _ (w0 z) (O.mul_nonneg _ _ (g0 z) (O.mul_nonneg _ _ (V0 _ _) (P' _ _)))
    have b0 : ∀ z, O.le K.zero ((fun z => K.mul (w z) (K.mul (g z) (K.mul (V (G.mu x (G.iv (γ t))) (G.mu z (G.iv (γ (t + 1))))) (pow K (ws K w g') V l n (G.mu z (G.iv (γ (t + 1)))) (G.mu y (G.iv (γ (t + 1 + n + 1)))))))) z) := fun z => O.mul_nonneg _ _ (w0 z) (O.mul_nonneg _ _ (g0 z) (O.mul_nonneg _ _ (V0 _ _) (P' _ _)))
    have ca : O.le (K.mul (sm K (fun z => K.mul (ws K w g z) (K.mul (V x z) (pow K (ws K w g) V l n z y))) l) (sm K (fun z => K.mul (ws K w g z) (K.mul (V x z) (pow K (ws K w g) V l n z y))) l)) (K.mul (K.mul κ (kk K κ n)) (K.mul (sm K (fun z => K.mul (w z) (K.mul (g z) (K.mul (V (G.mu x (γ t)) (G.mu z (γ (t + 1)))) (pow K (ws K w g') V l n (G.mu z (γ (t + 1))) (G.mu y (γ (t + 1 + n + 1))))))) l) (sm K (fun z => K.mul (w z) (K.mul (g z) (K.mul (V (G.mu x (G.iv (γ t))) (G.mu z (G.iv (γ (t + 1))))) (pow K (ws K w g') V l n (G.mu z (G.iv (γ (t + 1)))) (G.mu y (G.iv (γ (t + 1 + n + 1)))))))) l))) :=
      cs_r K O rt h1 (K.mul κ (kk K κ n)) (O.mul_nonneg _ _ κ0 (kk_nn K O κ κ0 n)) (fun z => K.mul (ws K w g z) (K.mul (V x z) (pow K (ws K w g) V l n z y))) (fun z => K.mul (w z) (K.mul (g z) (K.mul (V (G.mu x (γ t)) (G.mu z (γ (t + 1)))) (pow K (ws K w g') V l n (G.mu z (γ (t + 1))) (G.mu y (γ (t + 1 + n + 1))))))) (fun z => K.mul (w z) (K.mul (g z) (K.mul (V (G.mu x (G.iv (γ t))) (G.mu z (G.iv (γ (t + 1))))) (pow K (ws K w g') V l n (G.mu z (G.iv (γ (t + 1)))) (G.mu y (G.iv (γ (t + 1 + n + 1))))))))
        (fun z => O.mul_nonneg _ _ (u0 z) (O.mul_nonneg _ _ (V0 _ _) (P _ _))) a0 b0 tw l
    have sa := side (γ (t + 1)) (ga (t + 1)) (G.mu x (γ t)) (G.mu y (γ (t + 1 + n + 1)))
    have sb := side (G.iv (γ (t + 1))) (gb (t + 1)) (G.mu x (G.iv (γ t))) (G.mu y (G.iv (γ (t + 1 + n + 1))))
    have pr := PlaqMove.mul_sq K O _ _ _ _ (sm_nn K O _ l (fun z _ => a0 z)) (pow_nn K O (ws K w g') V l u0' V0 (n + 1) (G.mu x (G.iv (γ t))) (G.mu y (G.iv (γ (t + 1 + n + 1))))) sa sb
    refine O.le_trans _ _ _ ca ?_
    show O.le _ (K.mul (K.mul κ (kk K κ n)) (K.mul (pow K (ws K w g') V l (n + 1) (G.mu x (γ t)) (G.mu y (γ (t + 1 + n + 1)))) (pow K (ws K w g') V l (n + 1) (G.mu x (G.iv (γ t))) (G.mu y (G.iv (γ (t + 1 + n + 1)))))))
    refine of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ κ0 (kk_nn K O κ κ0 n)) (to_sub K O _ _ pr)) ?_
    generalize pow K (ws K w g') V l (n + 1) (G.mu x (γ t)) (G.mu y (γ (t + 1 + n + 1))) = A1
    generalize pow K (ws K w g') V l (n + 1) (G.mu x (G.iv (γ t))) (G.mu y (G.iv (γ (t + 1 + n + 1)))) = B1
    generalize sm K (fun z => K.mul (w z) (K.mul (g z) (K.mul (V (G.mu x (γ t)) (G.mu z (γ (t + 1)))) (pow K (ws K w g') V l n (G.mu z (γ (t + 1))) (G.mu y (γ (t + 1 + n + 1))))))) l = A2
    generalize sm K (fun z => K.mul (w z) (K.mul (g z) (K.mul (V (G.mu x (G.iv (γ t))) (G.mu z (G.iv (γ (t + 1))))) (pow K (ws K w g') V l n (G.mu z (G.iv (γ (t + 1)))) (G.mu y (G.iv (γ (t + 1 + n + 1)))))))) l = B2
    generalize K.mul κ (kk K κ n) = C
    lib_ring

end HolCut

#print axioms HolCut.shiftc
