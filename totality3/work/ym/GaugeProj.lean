/-
  ym/GaugeProj — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 35a): the kernel of a slice averaged over the gauge
  transformations of the second configuration (the sum over the time links).
  The kernel V is invariant when both configurations are transformed, V(τ_h x, τ_h y) = V(x, y), but not when one is.  The kernel with the
  time links summed is W(x, y) = Σ_h u(h) V(x, τ_h y).
    eqv      the powers of V are invariant when both arguments are transformed
    proj     **W^T(x, y) = Σ_h u(h) V^T(x, τ_h y)**: one average is enough for all the steps
    ri, le   **W^T is invariant in each argument alone**, the hypothesis on the squares in ym/OrbitCell
    sy       W^T is symmetric when V^T is
  The invariance of the finite sums is asked for the functions used only.
  Finite sums over an ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.OrbitCell

namespace GaugeProj

open YMChain UVRec GaussSum CellLoss PathShift GroupMv PairCube CubeMono OrbitCell
variable {R : Type} (K : DetChain.CRing R) {A H : Type} (w : A → R) (l : List A) (u : H → R) (m : List H) (V : A → A → R) (G : Gp H) (S : As G) (τ : H → A → A)

/-- the kernel with the time links summed -/
def W (x y : A) : R := I K u m (fun h => V x (τ h y))

variable (ac : ∀ g h x, τ g (τ h x) = τ (G.mu g h) x) (o1 : ∀ x, τ G.on x = x)
  (V1 : ∀ h x y, V (τ h x) (τ h y) = V x y)
  -- the invariance of the sum over the configurations, for the functions used
  (iA : ∀ n h x y, I K w l (fun z => K.mul (V x (τ h z)) (pow K w V l n (τ h z) y)) = I K w l (fun z => K.mul (V x z) (pow K w V l n z y)))
  -- the invariance of the sum over the gauge transformations, for the functions used
  (iL : ∀ n g x y, I K u m (fun h => pow K w V l n x (τ (G.mu g h) y)) = I K u m (fun h => pow K w V l n x (τ h y)))
  (iR : ∀ n g x y, I K u m (fun h => pow K w V l n x (τ (G.mu h g) y)) = I K u m (fun h => pow K w V l n x (τ h y)))
  (iV : ∀ n x y, I K u m (fun h => pow K w V l n x (τ (G.iv h) y)) = I K u m (fun h => pow K w V l n x (τ h y)))

theorem pow_s (F : A → A → R) (n : Nat) (x y : A) : pow K w F l (n + 1) x y = I K w l (fun z => K.mul (F x z) (pow K w F l n z y)) := by
  refine sm_cg K _ _ (fun z => ?_) l
  try rfl
  try lib_ring

include V1 iA in
/-- **the powers are invariant when both arguments are transformed** -/
theorem eqv : ∀ n h x y, pow K w V l n (τ h x) (τ h y) = pow K w V l n x y
  | 0, h, x, y => V1 h x y
  | n + 1, h, x, y => by
    rw [pow_s, pow_s, ← iA n h (τ h x) (τ h y)]
    exact I_cg K w l _ _ (fun z => by rw [V1, eqv n h z y])

include ac V1 iA iL in
/-- **one average is enough** -/
theorem proj (U : sm K u m = K.one) : ∀ n x y, pow K w (W K u m V τ) l n x y = I K u m (fun h => pow K w V l n x (τ h y))
  | 0, _, _ => rfl
  | n + 1, x, y => by
    rw [pow_s]
    have e1 : ∀ z, K.mul (W K u m V τ x z) (pow K w (W K u m V τ) l n z y) = I K u m (fun h => I K u m (fun g => K.mul (V x (τ h z)) (pow K w V l n (τ h z) (τ (G.mu h g) y)))) := fun z => by
      rw [proj U n z y]
      unfold W
      rw [I_mu]
      refine I_cg K u m _ _ (fun h => I_cg K u m _ _ (fun g => ?_))
      rw [← ac h g y, eqv K w l V τ V1 iA n h z (τ g y)]
    refine (I_cg K w l _ _ e1).trans ((sw2 K w l u m (fun h z => I K u m (fun g => K.mul (V x (τ h z)) (pow K w V l n (τ h z) (τ (G.mu h g) y))))).symm.trans ?_)
    have e2 : ∀ h, I K w l (fun z => I K u m (fun g => K.mul (V x (τ h z)) (pow K w V l n (τ h z) (τ (G.mu h g) y)))) = I K u m (fun g => pow K w V l (n + 1) x (τ g y)) := fun h => by
      refine (sw2 K w l u m (fun g z => K.mul (V x (τ h z)) (pow K w V l n (τ h z) (τ (G.mu h g) y)))).symm.trans ?_
      refine Eq.trans (I_cg K u m _ _ (fun g => ?_)) (iL (n + 1) h x y)
      exact (iA n h x (τ (G.mu h g) y)).trans (pow_s K w l V n x (τ (G.mu h g) y)).symm
    refine (I_cg K u m _ _ e2).trans ?_
    generalize I K u m (fun g => pow K w V l (n + 1) x (τ g y)) = c
    refine (sm_cg K _ (fun h => K.mul c (u h)) (fun h => K.mul_comm _ _) m).trans ?_
    rw [sm_sc, U, K.mul_comm, K.one_mul]

include ac V1 iA iL iR in
/-- **invariant in the second argument** -/
theorem ri (U : sm K u m = K.one) (n : Nat) (g : H) (x y : A) : pow K w (W K u m V τ) l n x (τ g y) = pow K w (W K u m V τ) l n x y := by
  rw [proj K w l u m V G τ ac V1 iA iL U n x (τ g y), proj K w l u m V G τ ac V1 iA iL U n x y, ← iR n g x y]
  exact I_cg K u m _ _ (fun h => by rw [ac])

include S ac o1 V1 iA iL in
/-- **invariant in the first argument** -/
theorem le (U : sm K u m = K.one) (n : Nat) (g : H) (x y : A) : pow K w (W K u m V τ) l n (τ g x) y = pow K w (W K u m V τ) l n x y := by
  rw [proj K w l u m V G τ ac V1 iA iL U n (τ g x) y, proj K w l u m V G τ ac V1 iA iL U n x y, ← iL n (G.iv g) x y]
  refine I_cg K u m _ _ (fun h => ?_)
  rw [← eqv K w l V τ V1 iA n g x (τ (G.mu (G.iv g) h) y), ac, G.can]

include S ac o1 V1 iA iL iV in
/-- symmetric -/
theorem sy (U : sm K u m = K.one) (n : Nat) (sn : ∀ x y, pow K w V l n x y = pow K w V l n y x) (x y : A) : pow K w (W K u m V τ) l n x y = pow K w (W K u m V τ) l n y x := by
  rw [proj K w l u m V G τ ac V1 iA iL U n x y, proj K w l u m V G τ ac V1 iA iL U n y x, ← iV n y x]
  refine I_cg K u m _ _ (fun h => ?_)
  rw [sn x (τ h y), ← eqv K w l V τ V1 iA n h y (τ (G.iv h) x), ac, S.ir, o1]

end GaugeProj

#print axioms GaugeProj.eqv
#print axioms GaugeProj.proj
#print axioms GaugeProj.ri
#print axioms GaugeProj.le
#print axioms GaugeProj.sy
