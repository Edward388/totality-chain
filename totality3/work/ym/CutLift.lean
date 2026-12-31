/-
  ym/CutLift — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-7g): moving one end of the power of a cut kernel
  whose steps are averaged over the time links.
    liftc   HolMove.lift with the weights g on the left and g' on the right: for W(x, y) = Σ_h u(h) V(x, τ_h y) and paths γ_h from a to
            cj_h g,  pow_g(W)(x, y)² ≤ κ^(n+1) pow_g'(W)(x a, y g) pow_g'(W)(x a⁻¹, y g⁻¹),  when g(z) ≤ g'(z γ_h(t)^(±1))
  The hypotheses pr and pr' (the powers of W are the averages of the powers of V) ask for the invariance of g and g' under τ; hR is the
  invariance of the sums, proved for the polynomial weight in ym/CutInv.
  Over every ordered commutative ring with Rt.  Lean 4 core only, no axioms.
-/
import ym.HolCut

namespace CutLift

open YMChain QBinom UVRec GaussSum CellLoss PathShift GroupMv PairCube CubeMono PolyInv
open HolMove (kk kk_nn cs_r)
open LargeCut (ws)
open GaugeProj (W)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {A H : Type} (G : Gp A) (w : A → R) (l : List A) (V : A → A → R)
variable (u : H → R) (m : List H) (τ : H → A → A) (cj : H → A → A) (tc : ∀ h x g, G.mu (τ h x) (cj h g) = τ h (G.mu x g)) (ci : ∀ h g, G.iv (cj h g) = cj h (G.iv g))

include tc ci in
/-- **the cut kernel with the time links summed** -/
theorem liftc (rt : Rt K O) (h1 : O.le K.zero K.one) (w0 : ∀ z, O.le K.zero (w z)) (u0 : ∀ h, O.le K.zero (u h)) (V0 : ∀ x y, O.le K.zero (V x y)) (κ : R) (κ0 : O.le K.zero κ)
    (g g' : A → R) (g0 : ∀ z, O.le K.zero (g z)) (g0' : ∀ z, O.le K.zero (g' z))
    (hR : ∀ n x y, Ri K G w l (fun z => K.mul (g' z) (K.mul (V x z) (pow K (ws K w g') V l n z y)))) (n : Nat)
    (pr : ∀ x y, pow K (ws K w g) (W K u m V τ) l n x y = I K u m (fun h => pow K (ws K w g) V l n x (τ h y)))
    (pr' : ∀ x y, pow K (ws K w g') (W K u m V τ) l n x y = I K u m (fun h => pow K (ws K w g') V l n x (τ h y)))
    (a q : A) (γ : H → Nat → A) (γ0 : ∀ h, γ h 0 = a) (γT : ∀ h, γ h (0 + n + 1) = cj h q)
    (ga : ∀ h t z, O.le (g z) (g' (G.mu z (γ h t)))) (gb : ∀ h t z, O.le (g z) (g' (G.mu z (G.iv (γ h t)))))
    (hs : ∀ h t x y, O.le (K.mul (V x y) (V x y)) (K.mul κ (K.mul (V (G.mu x (γ h t)) (G.mu y (γ h (t + 1)))) (V (G.mu x (G.iv (γ h t))) (G.mu y (G.iv (γ h (t + 1)))))))) (x y : A) :
    O.le (K.mul (pow K (ws K w g) (W K u m V τ) l n x y) (pow K (ws K w g) (W K u m V τ) l n x y))
      (K.mul (kk K κ n) (K.mul (pow K (ws K w g') (W K u m V τ) l n (G.mu x a) (G.mu y q)) (pow K (ws K w g') (W K u m V τ) l n (G.mu x (G.iv a)) (G.mu y (G.iv q))))) := by
  have q0 := pow_nn K O (ws K w g) V l (fun z => O.mul_nonneg _ _ (g0 z) (w0 z)) V0 n
  have q0' := pow_nn K O (ws K w g') V l (fun z => O.mul_nonneg _ _ (g0' z) (w0 z)) V0 n
  rw [pr, pr', pr']
  refine cs_r K O rt h1 (kk K κ n) (kk_nn K O κ κ0 n) (fun h => K.mul (u h) (pow K (ws K w g) V l n x (τ h y))) _ _ (fun h => O.mul_nonneg _ _ (u0 h) (q0 _ _))
    (fun h => O.mul_nonneg _ _ (u0 h) (q0' _ _)) (fun h => O.mul_nonneg _ _ (u0 h) (q0' _ _)) (fun h => ?_) m
  have s := HolCut.shiftc K O G w l V rt h1 w0 V0 κ κ0 g g' g0 g0' hR (γ h) (ga h) (gb h) (hs h) n 0 x (τ h y)
  rw [γ0 h, γT h, ci, tc, tc] at s
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ (TwistGap.sq0 K O (u h)) (to_sub K O _ _ s)) ?_
  generalize pow K (ws K w g) V l n x (τ h y) = p
  generalize pow K (ws K w g') V l n (G.mu x a) (τ h (G.mu y q)) = p1
  generalize pow K (ws K w g') V l n (G.mu x (G.iv a)) (τ h (G.mu y (G.iv q))) = p2
  generalize kk K κ n = k
  generalize u h = v
  lib_ring

end CutLift

#print axioms CutLift.liftc
