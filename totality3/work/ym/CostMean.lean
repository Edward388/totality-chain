/-
  ym/CostMean — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 38): the mean cost of ym/GaugeMid when the cost of a step
  depends on the pair of points only.
    kp_c      a constant cost d on each of the n + 1 steps costs (n + 1) d
    mean      **if β(p q⁻¹) d(p,q) ≤ β'(p q⁻¹) then the mean cost is at most (n + 1) Σ_ω β'(ω) Σ_u d(ω u) d(u), d(x) = W^T(x,x)**
  So the hypothesis hD of ym/GaugeMid becomes a comparison of two weights on the group against the same correlation.
  Finite sums over an ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.GaugeMid

namespace CostMean

open YMChain QBinom UVRec GaussSum CellLoss PathShift PathMean TwoLoop CellPair GroupMv PairCube CubeMono PolyInv GaugeMid
open SU2Char (cN)
open InvLoss hiding Hh
open CellMean (nu as_two)
open GaugeProj (W)
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **a constant cost** -/
theorem kp_c {A : Type} (w : A → R) (V : A → A → R) (l : List A) (k : Nat → A → A → R) (d : R) (h : ∀ t x y, k t x y = d) :
    ∀ n t x y, kp K w V l k t n x y = K.mul (K.mul (cN K (n + 1)) d) (pow K w V l n x y)
  | 0, t, x, y => by
    show K.mul (k t x y) (V x y) = K.mul (K.mul (K.add K.one K.zero) d) (V x y)
    rw [h]
    lib_ring
  | n + 1, t, x, y => by
    show sm K (fun z => K.mul (w z) (K.mul (V x z) (K.add (K.mul (k t x z) (pow K w V l n z y)) (kp K w V l k (t + 1) n z y)))) l = K.mul (K.mul (cN K (n + 1 + 1)) d) (sm K (fun z => K.mul (w z) (K.mul (V x z) (pow K w V l n z y))) l)
    rw [← sm_sc]
    refine sm_cg K _ _ (fun z => ?_) l
    rw [h, kp_c w V l k d h n (t + 1) z y]
    show _ = K.mul (K.mul (K.add K.one (cN K (n + 1))) d) _
    generalize cN K (n + 1) = c
    generalize pow K w V l n z y = p
    generalize V x z = q
    generalize w z = r
    lib_ring

variable {A H : Type} (G : Gp A) (S : As G) (w : A → R) (l : List A) (V : A → A → R) (β β' : A → R) (n : Nat) (u : H → R) (m : List H) (τ : H → A → A)

include S in
/-- **the mean cost** -/
theorem mean (h1 : O.le K.zero K.one) (w0 : ∀ z, O.le K.zero (w z)) (u0 : ∀ h, O.le K.zero (u h)) (V0 : ∀ x y, O.le K.zero (V x y))
    (pr : ∀ x y, pow K w (W K u m V τ) l n x y = I K u m (fun h => pow K w V l n x (τ h y)))
    (U : ∀ z, Ri K G w l (fun y => K.mul (β' (G.mu y (G.iv z))) (K.mul (di K w l (W K u m V τ) n y) (di K w l (W K u m V τ) n z))))
    (dd : A × A → R) (δ : (A × A) × (H × H) → Nat → A × A → A × A → R) (hδ : ∀ i t x y, δ i t x y = dd i.1)
    (hb : ∀ p : A × A, O.le (K.mul (β (G.mu p.1 (G.iv p.2))) (dd p)) (β' (G.mu p.1 (G.iv p.2)))) :
    O.le (sm K (fun i => K.mul (nx K u (nu K G w β) i) (kp K (w2 K w) (V2 K V) (prs l l) (δ i) 0 n i.1 (τ i.2.1 i.1.1, τ i.2.2 i.1.2))) (lx m (prs l l)))
      (K.mul (cN K (n + 1)) (I K w l (fun g => K.mul (β' g) (au K G w l (di K w l (W K u m V τ) n) g)))) := by
  have PN : ∀ x y, O.le K.zero (pow K w (W K u m V τ) l n x y) := fun x y => by
    rw [pr]
    exact I_nn K O u m u0 _ (fun h => pow_nn K O w V l w0 V0 n _ _)
  -- the cost of a pair in front
  have e1 : sm K (fun i => K.mul (nx K u (nu K G w β) i) (kp K (w2 K w) (V2 K V) (prs l l) (δ i) 0 n i.1 (τ i.2.1 i.1.1, τ i.2.2 i.1.2))) (lx m (prs l l)) =
      K.mul (cN K (n + 1)) (sm K (fun i : (A × A) × (H × H) => K.mul (nx K u (fun p => K.mul (nu K G w β p) (dd p)) i)
        (K.mul (pow K w V l n i.1.1 (τ i.2.1 i.1.1)) (pow K w V l n i.1.2 (τ i.2.2 i.1.2)))) (lx m (prs l l))) := by
    rw [← sm_sc]
    refine sm_cg K _ _ (fun i => ?_) _
    rw [kp_c K (w2 K w) (V2 K V) (prs l l) (δ i) (dd i.1) (hδ i) n 0, pow_two]
    show K.mul (K.mul (nu K G w β i.1) (w2 K u i.2)) _ = K.mul _ (K.mul (K.mul (K.mul (nu K G w β i.1) (dd i.1)) (w2 K u i.2)) _)
    generalize K.mul (pow K w V l n i.1.1 (τ i.2.1 i.1.1)) (pow K w V l n i.1.2 (τ i.2.2 i.1.2)) = a
    generalize nu K G w β i.1 = b
    generalize w2 K u i.2 = c
    generalize dd i.1 = d
    generalize cN K (n + 1) = z
    lib_ring
  have e2 := ix K u m (fun p => K.mul (nu K G w β p) (dd p)) (prs l l) (fun p h => pow K w V l n p.1 (τ h p.1)) (fun p h => pow K w V l n p.2 (τ h p.2))
  have e3 : O.le (sm K (fun p : A × A => K.mul (K.mul (nu K G w β p) (dd p)) (K.mul (I K u m (fun h => pow K w V l n p.1 (τ h p.1))) (I K u m (fun h => pow K w V l n p.2 (τ h p.2))))) (prs l l))
      (sm K (fun p : A × A => K.mul (nu K G w β' p) (K.mul (di K w l (W K u m V τ) n p.1) (di K w l (W K u m V τ) n p.2))) (prs l l)) := by
    refine sm_mo K O _ _ _ (fun p _ => ?_)
    rw [← pr, ← pr]
    have a := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (w0 p.1) (w0 p.2)) (O.mul_nonneg _ _ (PN p.1 p.1) (PN p.2 p.2))) (to_sub K O _ _ (hb p))
    refine of_cert K O _ _ _ a ?_
    show K.add (K.mul (K.mul (K.mul (w p.1) (w p.2)) (β' (G.mu p.1 (G.iv p.2)))) (K.mul (pow K w (W K u m V τ) l n p.1 p.1) (pow K w (W K u m V τ) l n p.2 p.2)))
      (K.neg (K.mul (K.mul (K.mul (K.mul (w p.1) (w p.2)) (β (G.mu p.1 (G.iv p.2)))) (dd p)) (K.mul (pow K w (W K u m V τ) l n p.1 p.1) (pow K w (W K u m V τ) l n p.2 p.2)))) = _
    generalize pow K w (W K u m V τ) l n p.1 p.1 = x1
    generalize pow K w (W K u m V τ) l n p.2 p.2 = x2
    generalize β (G.mu p.1 (G.iv p.2)) = x3
    generalize β' (G.mu p.1 (G.iv p.2)) = x4
    generalize dd p = x5
    generalize w p.1 = x6
    generalize w p.2 = x7
    lib_ring
  have e4 : sm K (fun p : A × A => K.mul (nu K G w β' p) (K.mul (di K w l (W K u m V τ) n p.1) (di K w l (W K u m V τ) n p.2))) (prs l l) =
      I K w l (fun g => K.mul (β' g) (au K G w l (di K w l (W K u m V τ) n) g)) :=
    (as_two K G w l β' (fun y z => K.mul (di K w l (W K u m V τ) n y) (di K w l (W K u m V τ) n z))).trans (same K G S w l β' (di K w l (W K u m V τ) n) U)
  have e5 := O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ e2) (O.le_trans _ _ _ e3 (TripleE.le_of_eq' K O _ _ e4))
  rw [e1]
  exact of_cert K O _ _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 (n + 1)) (to_sub K O _ _ e5)) (by
    generalize cN K (n + 1) = z
    lib_ring)

end CostMean

#print axioms CostMean.kp_c
#print axioms CostMean.mean
