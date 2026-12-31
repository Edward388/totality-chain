/-
  ym/BlockCS — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47e-1): the inequality of Cauchy and Schwarz between the
  blocks of a kernel which is a square.
  M(p,q) = Σ_z u(z) S(p,z) S(q,z) with S ≥ 0; e, e' : B → P are two blocks, G_e(z,z') = Σ_y w(y) S(e y,z) S(e y,z').
    sq     (Σ f)² as a double sum
    gram   Σ_y Σ_y' M(e y, e' y')² = Σ_z Σ_z' G_e(z,z') G_e'(z,z')
    main   **(Σ_y Σ_y' M(e y, e' y')²)² ≤ (Σ_y Σ_y' M(e y, e y')²) (Σ_y Σ_y' M(e' y, e' y')²)**
  Finite sums over an ordered commutative ring with Rt.  Lean 4 core only, no axioms.
-/
import ym.HolMove
import ym.FibLoss

namespace BlockCS

open YMChain UVRec GaussSum CellLoss PathShift CubeMono
open FibLoss (sw)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {P Z B : Type} (u : Z → R) (m : List Z) (w : B → R) (l : List B) (S : P → Z → R)

theorem sq (f g : Z → R) : K.mul (I K u m f) (I K u m g) = I K u m (fun z => I K u m (fun z' => K.mul (f z) (g z'))) := by
  refine Eq.symm ((I_cg K u m _ (fun z => K.mul (I K u m g) (f z)) (fun z => ?_)).trans ((I_c K u m _ f).trans (K.mul_comm _ _)))
  exact (I_c K u m (f z) g).trans (K.mul_comm _ _)

def Gr (e : B → P) (z z' : Z) : R := I K w l (fun y => K.mul (S (e y) z) (S (e y) z'))
def Mk (p q : P) : R := I K u m (fun z => K.mul (S p z) (S q z))
def hh (e e' : B → P) : R := I K w l (fun y => I K w l (fun y' => K.mul (Mk K u m S (e y) (e' y')) (Mk K u m S (e y) (e' y'))))

theorem gram (e e' : B → P) : hh K u m w l S e e' = I K u m (fun z => I K u m (fun z' => K.mul (Gr K w l S e z z') (Gr K w l S e' z z'))) := by
  have a : ∀ y y', K.mul (Mk K u m S (e y) (e' y')) (Mk K u m S (e y) (e' y')) =
      I K u m (fun z => I K u m (fun z' => K.mul (K.mul (S (e y) z) (S (e y) z')) (K.mul (S (e' y') z) (S (e' y') z')))) := fun y y' => by
    refine (sq K u m _ _).trans (I_cg K u m _ _ (fun z => I_cg K u m _ _ (fun z' => ?_)))
    show K.mul (K.mul (S (e y) z) (S (e' y') z)) (K.mul (S (e y) z') (S (e' y') z')) = _
    generalize S (e y) z = p1
    generalize S (e y) z' = p2
    generalize S (e' y') z = p3
    generalize S (e' y') z' = p4
    lib_ring
  have b : ∀ z z', K.mul (Gr K w l S e z z') (Gr K w l S e' z z') =
      I K w l (fun y => I K w l (fun y' => K.mul (K.mul (S (e y) z) (S (e y) z')) (K.mul (S (e' y') z) (S (e' y') z')))) := fun z z' => sq K w l _ _
  refine (I_cg K w l _ _ (fun y => (I_cg K w l _ _ (fun y' => a y y')).trans
    ((sw K w u m (fun y' z => I K u m (fun z' => K.mul (K.mul (S (e y) z) (S (e y) z')) (K.mul (S (e' y') z) (S (e' y') z')))) l).trans
      (I_cg K u m _ _ (fun z => sw K w u m (fun y' z' => K.mul (K.mul (S (e y) z) (S (e y) z')) (K.mul (S (e' y') z) (S (e' y') z'))) l))))).trans ?_
  refine (sw K w u m (fun y z => I K u m (fun z' => I K w l (fun y' => K.mul (K.mul (S (e y) z) (S (e y) z')) (K.mul (S (e' y') z) (S (e' y') z'))))) l).trans ?_
  refine I_cg K u m _ _ (fun z => ?_)
  refine (sw K w u m (fun y z' => I K w l (fun y' => K.mul (K.mul (S (e y) z) (S (e y) z')) (K.mul (S (e' y') z) (S (e' y') z')))) l).trans ?_
  exact I_cg K u m _ _ (fun z' => (b z z').symm)

variable (rt : Rt K O) (h1 : O.le K.zero K.one) (u0 : ∀ z, O.le K.zero (u z)) (w0 : ∀ y, O.le K.zero (w y)) (S0 : ∀ p z, O.le K.zero (S p z))

include rt h1 u0 in
/-- one sum -/
theorem cs1 (f a b : Z → R) (f0 : ∀ z, O.le K.zero (f z)) (a0 : ∀ z, O.le K.zero (a z)) (b0 : ∀ z, O.le K.zero (b z)) (h : ∀ z, O.le (K.mul (f z) (f z)) (K.mul (a z) (b z))) :
    O.le (K.mul (I K u m f) (I K u m f)) (K.mul (I K u m a) (I K u m b)) := by
  have q := HolMove.cs_r K O rt h1 K.one h1 (fun z => K.mul (u z) (f z)) (fun z => K.mul (u z) (a z)) (fun z => K.mul (u z) (b z))
    (fun z => O.mul_nonneg _ _ (u0 z) (f0 z)) (fun z => O.mul_nonneg _ _ (u0 z) (a0 z)) (fun z => O.mul_nonneg _ _ (u0 z) (b0 z)) (fun z => by
      refine of_cert K O _ _ _ (O.mul_nonneg _ _ (TwistGap.sq0 K O (u z)) (to_sub K O _ _ (h z))) ?_
      show K.add (K.mul K.one (K.mul (K.mul (u z) (a z)) (K.mul (u z) (b z)))) (K.neg (K.mul (K.mul (u z) (f z)) (K.mul (u z) (f z)))) = _
      generalize u z = r
      generalize f z = p
      generalize a z = p1
      generalize b z = p2
      lib_ring) m
  rw [K.one_mul] at q
  exact q

include rt h1 u0 w0 S0 in
/-- **the blocks** -/
theorem main (e e' : B → P) : O.le (K.mul (hh K u m w l S e e') (hh K u m w l S e e')) (K.mul (hh K u m w l S e e) (hh K u m w l S e' e')) := by
  have G0 : ∀ (f : B → P) z z', O.le K.zero (Gr K w l S f z z') := fun f z z' => I_nn K O w l w0 _ (fun y => O.mul_nonneg _ _ (S0 _ _) (S0 _ _))
  have N : ∀ (f g : B → P) z, O.le K.zero (I K u m (fun z' => K.mul (Gr K w l S f z z') (Gr K w l S g z z'))) := fun f g z => I_nn K O u m u0 _ (fun z' => O.mul_nonneg _ _ (G0 f z z') (G0 g z z'))
  rw [gram, gram, gram]
  refine cs1 K O u m rt h1 u0 _ _ _ (N e e') (N e e) (N e' e') (fun z => ?_)
  refine cs1 K O u m rt h1 u0 _ _ _ (fun z' => O.mul_nonneg _ _ (G0 e z z') (G0 e' z z')) (fun z' => O.mul_nonneg _ _ (G0 e z z') (G0 e z z')) (fun z' => O.mul_nonneg _ _ (G0 e' z z') (G0 e' z z')) (fun z' => ?_)
  refine of_cert K O _ _ _ (O.le_refl K.zero) ?_
  generalize Gr K w l S e z z' = p
  generalize Gr K w l S e' z z' = q
  lib_ring

end BlockCS

#print axioms BlockCS.gram
#print axioms BlockCS.main
