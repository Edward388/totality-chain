/-
  ym/OrbitCell — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 33): the peak of the cell weight after an average
  over the gauge orbit.
  In ym/ConcLoss the squares of the power over the pairs of one cell are bounded with the peak β(1) of the cell weight.  The diagonal d is
  constant on the gauge orbits, so two independent points are rarely in one cell, although their orbits are close.  The squares are constant
  on the orbits too, so the weight β may be averaged over the orbit of the second point before its supremum is taken.
    orb       **Σ_p Σ_q k(p,q) S(p,q) ≤ B Σ_p Σ_q S(p,q)** when S ≥ 0 is invariant under every map τ_h of the second point, the sum over q
              is invariant for the functions used, and the average Σ_h u(h) k(p, τ_h⁻¹ q) is at most B, with Σ_h u(h) = 1
    comb      with ConcLoss.mid: e Z ≤ Σ_p Σ_q k S gives e Z ≤ B hs
  Finite sums over an ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.ConcLoss

namespace OrbitCell

open YMChain QBinom UVRec GaussSum CellLoss CubeMono PosCube
variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {A H : Type} (w : A → R) (l : List A) (u : H → R) (m : List H) (k S : A → A → R) (τ : H → A → A)

theorem sw2 (F : H → A → R) : I K u m (fun h => I K w l (F h)) = I K w l (fun q => I K u m (fun h => F h q)) := by
  refine (sm_cg K _ _ (fun h => (sm_sc K (u h) (fun q => K.mul (w q) (F h q)) l).symm) m).trans ?_
  refine (LoopMean.sw K (fun (h : H) (q : A) => K.mul (u h) (K.mul (w q) (F h q))) l m).trans ?_
  refine sm_cg K _ _ (fun q => ?_) l
  exact (sm_cg K _ _ (fun h => by lib_ring) m).trans (sm_sc K (w q) (fun h => K.mul (u h) (F h q)) m)

/-- the sum over the pairs with the weight averaged over the orbit -/
theorem avo (U : sm K u m = K.one) (Si : ∀ h p q, S p (τ h q) = S p q) (inv : ∀ h p, I K w l (fun q => K.mul (k p (τ h q)) (S p (τ h q))) = I K w l (fun q => K.mul (k p q) (S p q))) (p : A) :
    I K w l (fun q => K.mul (k p q) (S p q)) = I K w l (fun q => K.mul (I K u m (fun h => k p (τ h q))) (S p q)) := by
  have e1 : I K u m (fun h => I K w l (fun q => K.mul (k p (τ h q)) (S p (τ h q)))) = I K w l (fun q => K.mul (k p q) (S p q)) := by
    refine (I_cg K u m _ (fun _ => K.mul (I K w l (fun q => K.mul (k p q) (S p q))) K.one) (fun h => by rw [inv h p, K.mul_comm, K.one_mul])).trans ?_
    rw [I_c]
    have e2 : I K u m (fun _ => K.one) = K.one := (sm_cg K _ _ (fun h => by rw [K.mul_comm, K.one_mul]) m).trans U
    rw [e2, K.mul_comm, K.one_mul]
  rw [← e1, sw2]
  refine I_cg K w l _ _ (fun q => ?_)
  refine (I_cg K u m _ (fun h => K.mul (S p q) (k p (τ h q))) (fun h => by rw [Si h p q, K.mul_comm])).trans ?_
  rw [I_c, K.mul_comm]

/-- **the squares over the pairs of a cell** -/
theorem orb (w0 : ∀ x, O.le K.zero (w x)) (S0 : ∀ p q, O.le K.zero (S p q)) (U : sm K u m = K.one) (Si : ∀ h p q, S p (τ h q) = S p q)
    (inv : ∀ h p, I K w l (fun q => K.mul (k p (τ h q)) (S p (τ h q))) = I K w l (fun q => K.mul (k p q) (S p q)))
    (B : R) (hB : ∀ p q, O.le (I K u m (fun h => k p (τ h q))) B) :
    O.le (I K w l (fun p => I K w l (fun q => K.mul (k p q) (S p q)))) (K.mul B (I K w l (fun p => I K w l (S p)))) := by
  refine O.le_trans _ _ _ (I_mo K O w l w0 _ (fun p => K.mul B (I K w l (S p))) (fun p => ?_)) (TripleE.le_of_eq' K O _ _ (I_c K w l B _))
  rw [avo K w l u m k S τ U Si inv p, ← I_c]
  refine I_mo K O w l w0 _ _ (fun q => ?_)
  exact of_cert K O _ _ _ (O.mul_nonneg _ _ (S0 p q) (to_sub K O _ _ (hB p q))) (by
    generalize I K u m (fun h => k p (τ h q)) = t
    lib_ring)

/-- **the loss with the peak of the averaged weight** -/
theorem comb (w0 : ∀ x, O.le K.zero (w x)) (S0 : ∀ p q, O.le K.zero (S p q)) (U : sm K u m = K.one) (Si : ∀ h p q, S p (τ h q) = S p q)
    (inv : ∀ h p, I K w l (fun q => K.mul (k p (τ h q)) (S p (τ h q))) = I K w l (fun q => K.mul (k p q) (S p q)))
    (B : R) (hB : ∀ p q, O.le (I K u m (fun h => k p (τ h q))) B) (Z hs : R) (hZ : O.le Z (I K w l (fun p => I K w l (fun q => K.mul (k p q) (S p q)))))
    (hH : I K w l (fun p => I K w l (S p)) = hs) : O.le Z (K.mul B hs) := by
  rw [← hH]
  exact O.le_trans _ _ _ hZ (orb K O w l u m k S τ w0 S0 U Si inv B hB)

end OrbitCell

#print axioms OrbitCell.sw2
#print axioms OrbitCell.avo
#print axioms OrbitCell.orb
#print axioms OrbitCell.comb
