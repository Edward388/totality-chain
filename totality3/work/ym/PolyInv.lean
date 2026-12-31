/-
  ym/PolyInv — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 30c-1): the comparison Cube of ym/AvgLoss from Push, with
  the invariance of the weighted sum assumed only for the functions to which it is applied.
  ym/PairCube and ym/CubeMono assume it for every function, which no finite sum on SU(2) satisfies; the exact finite sums of ym/CubSph
  satisfy it for polynomials of bounded degree, and each function below is a polynomial when d, χ and r are.
    Ri, Li    the sum of f does not change when its argument is multiplied on the right, on the left
    same      Σ_y Σ_z β(y z⁻¹) d(y) d(z) = Σ_ω β(ω) a(ω)
    form, form1   the two sums as quadratic forms
    Use       the list of the functions for which the invariance is used
    mono      **Σ β_r a ≤ Σ β a**
    cube      **Push for the one function a gives Cube with J' = C**
  Finite sums over an ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.CubeMono

namespace PolyInv

open YMChain QBinom UVRec GaussSum CellLoss PathShift GroupMv PairCube CubeMono

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

section
variable {A : Type} (G : Gp A) (S : As G) (w : A → R) (l : List A)

def Ri (f : A → R) : Prop := ∀ g, I K w l (fun z => f (G.mu z g)) = I K w l f
def Li (f : A → R) : Prop := ∀ g, I K w l (fun z => f (G.mu g z)) = I K w l f

include S in
theorem same (β d : A → R) (h : ∀ z, Ri K G w l (fun y => K.mul (β (G.mu y (G.iv z))) (K.mul (d y) (d z)))) :
    I K w l (fun y => I K w l (fun z => K.mul (β (G.mu y (G.iv z))) (K.mul (d y) (d z)))) = I K w l (fun g => K.mul (β g) (au K G w l d g)) := by
  rw [I_sw K w l (fun y z => K.mul (β (G.mu y (G.iv z))) (K.mul (d y) (d z)))]
  rw [I_cg K w l _ _ (fun z => (h z z).symm)]
  rw [I_sw K w l (fun z y => K.mul (β (G.mu (G.mu y z) (G.iv z))) (K.mul (d (G.mu y z)) (d z)))]
  refine I_cg K w l _ _ (fun g => ?_)
  refine Eq.trans ?_ (I_c K w l (β g) (fun u => K.mul (d (G.mu g u)) (d u)))
  exact I_cg K w l _ _ (fun u => by rw [rat G S g u])

variable (χ d : A → R) (r : A → A → R)

/-- **the functions for which the invariance is used** -/
structure Use : Prop where
  a1 : ∀ z, Ri K G w l (fun y => K.mul (sp K G w l χ r (G.mu y (G.iv z))) (K.mul (d y) (d z)))
  a2 : ∀ z, Ri K G w l (fun y => K.mul (au K G w l χ (G.mu y (G.iv z))) (K.mul (d y) (d z)))
  b1 : ∀ y z, Li K G w l (fun x => I K w l (fun x' => K.mul (r x x') (K.mul (χ (G.mu y x)) (χ (G.mu z x')))))
  b2 : ∀ y z x, Li K G w l (fun x' => K.mul (r x x') (K.mul (χ (G.mu y x)) (χ (G.mu z x'))))
  b3 : ∀ y z, Li K G w l (fun x => K.mul (χ (G.mu y x)) (χ (G.mu z x)))

variable (U : Use K G w l χ d r)

include S U in
theorem ov (y z : A) : I K w l (fun x => K.mul (χ (G.mu y x)) (χ (G.mu z x))) = au K G w l χ (G.mu y (G.iv z)) := by
  rw [← U.b3 y z (G.iv z)]
  refine I_cg K w l _ _ (fun x => ?_)
  show K.mul (χ (G.mu y (G.mu (G.iv z) x))) (χ (G.mu z (G.mu (G.iv z) x))) = _
  rw [G.can, S.as]

include S U in
theorem sp_ov (ri : ∀ g x x', r (G.mu g x) (G.mu g x') = r x x') (y z : A) :
    I K w l (fun x => I K w l (fun x' => K.mul (r x x') (K.mul (χ (G.mu y x)) (χ (G.mu z x'))))) = sp K G w l χ r (G.mu y (G.iv z)) := by
  rw [← U.b1 y z (G.iv z)]
  unfold sp
  refine I_cg K w l _ _ (fun x => ?_)
  refine (U.b2 y z (G.mu (G.iv z) x) (G.iv z)).symm.trans (I_cg K w l _ _ (fun x' => ?_))
  show K.mul (r (G.mu (G.iv z) x) (G.mu (G.iv z) x')) (K.mul (χ (G.mu y (G.mu (G.iv z) x))) (χ (G.mu z (G.mu (G.iv z) x')))) = _
  rw [ri, G.can, S.as]

include S U in
theorem form (ri : ∀ g x x', r (G.mu g x) (G.mu g x') = r x x') :
    I K w l (fun g => K.mul (sp K G w l χ r g) (au K G w l d g)) = I K w l (fun x => I K w l (fun x' => K.mul (r x x') (K.mul (tl K G w l χ d x) (tl K G w l χ d x')))) := by
  rw [← same K G S w l (sp K G w l χ r) d U.a1]
  have b : ∀ y z, K.mul (sp K G w l χ r (G.mu y (G.iv z))) (K.mul (d y) (d z)) =
      I K w l (fun x => I K w l (fun x' => K.mul (r x x') (K.mul (K.mul (d y) (χ (G.mu y x))) (K.mul (d z) (χ (G.mu z x')))))) := fun y z => by
    rw [← sp_ov K G S w l χ d r U ri y z, K.mul_comm, ← I_c]
    refine I_cg K w l _ _ (fun x => ?_)
    rw [← I_c]
    exact I_cg K w l _ _ (fun x' => by lib_ring)
  have c : ∀ x x', K.mul (r x x') (K.mul (tl K G w l χ d x) (tl K G w l χ d x')) =
      I K w l (fun y => I K w l (fun z => K.mul (r x x') (K.mul (K.mul (d y) (χ (G.mu y x))) (K.mul (d z) (χ (G.mu z x')))))) := fun x x' => by
    unfold tl
    rw [I_mu, ← I_c]
    exact I_cg K w l _ _ (fun y => (I_c K w l _ _).symm)
  rw [I_cg K w l _ _ (fun y => I_cg K w l _ _ (fun z => b y z)), I_cg K w l _ _ (fun x => I_cg K w l _ _ (fun x' => c x x'))]
  rw [I_cg K w l _ _ (fun y => I_sw K w l (fun z x => I K w l (fun x' => K.mul (r x x') (K.mul (K.mul (d y) (χ (G.mu y x))) (K.mul (d z) (χ (G.mu z x')))))))]
  rw [I_sw K w l (fun y x => I K w l (fun z => I K w l (fun x' => K.mul (r x x') (K.mul (K.mul (d y) (χ (G.mu y x))) (K.mul (d z) (χ (G.mu z x')))))))]
  refine I_cg K w l _ _ (fun x => ?_)
  rw [I_cg K w l _ _ (fun y => I_sw K w l (fun z x' => K.mul (r x x') (K.mul (K.mul (d y) (χ (G.mu y x))) (K.mul (d z) (χ (G.mu z x'))))))]
  exact I_sw K w l (fun y x' => I K w l (fun z => K.mul (r x x') (K.mul (K.mul (d y) (χ (G.mu y x))) (K.mul (d z) (χ (G.mu z x'))))))

include S U in
theorem form1 : I K w l (fun g => K.mul (au K G w l χ g) (au K G w l d g)) = I K w l (fun x => K.mul (tl K G w l χ d x) (tl K G w l χ d x)) := by
  rw [← same K G S w l (au K G w l χ) d U.a2]
  have b : ∀ y z, K.mul (au K G w l χ (G.mu y (G.iv z))) (K.mul (d y) (d z)) = I K w l (fun x => K.mul (K.mul (d y) (χ (G.mu y x))) (K.mul (d z) (χ (G.mu z x)))) := fun y z => by
    rw [← ov K G S w l χ d r U y z, K.mul_comm, ← I_c]
    exact I_cg K w l _ _ (fun x => by lib_ring)
  have c : ∀ x, K.mul (tl K G w l χ d x) (tl K G w l χ d x) = I K w l (fun y => I K w l (fun z => K.mul (K.mul (d y) (χ (G.mu y x))) (K.mul (d z) (χ (G.mu z x))))) := fun x => by
    unfold tl
    rw [I_mu]
  rw [I_cg K w l _ _ (fun y => I_cg K w l _ _ (fun z => b y z)), I_cg K w l _ _ c]
  rw [I_cg K w l _ _ (fun y => I_sw K w l (fun z x => K.mul (K.mul (d y) (χ (G.mu y x))) (K.mul (d z) (χ (G.mu z x)))))]
  exact I_sw K w l (fun y x => I K w l (fun z => K.mul (K.mul (d y) (χ (G.mu y x))) (K.mul (d z) (χ (G.mu z x)))))

include S U in
/-- **a spread weight gives a smaller sum** -/
theorem mono (w0 : ∀ z, O.le K.zero (w z)) (ri : ∀ g x x', r (G.mu g x) (G.mu g x') = r x x') (r0 : ∀ x x', O.le K.zero (r x x')) (rs : ∀ x x', r x x' = r x' x)
    (r1 : ∀ x, O.le (I K w l (r x)) K.one) :
    O.le (I K w l (fun g => K.mul (sp K G w l χ r g) (au K G w l d g))) (I K w l (fun g => K.mul (au K G w l χ g) (au K G w l d g))) := by
  rw [form K G S w l χ d r U ri, form1 K G S w l χ d r U]
  exact schur K O w l r w0 r0 rs r1 (tl K G w l χ d)

include S U in
/-- **Cube from the comparison of the weights on the one function a** -/
theorem cube (w0 : ∀ z, O.le K.zero (w z)) (ri : ∀ g x x', r (G.mu g x) (G.mu g x') = r x x') (r0 : ∀ x x', O.le K.zero (r x x')) (rs : ∀ x x', r x x' = r x' x)
    (r1 : ∀ x, O.le (I K w l (r x)) K.one) (C : R) (C0 : O.le K.zero C)
    (h : O.le (I K w l (fun g => K.mul (au K G w l χ g) (au K G w l d (G.mu g (G.mu g g))))) (K.mul C (I K w l (fun g => K.mul (sp K G w l χ r g) (au K G w l d g))))) :
    O.le (I K w l (fun g => K.mul (au K G w l χ g) (au K G w l d (G.mu g (G.mu g g))))) (K.mul C (I K w l (fun g => K.mul (au K G w l χ g) (au K G w l d g)))) :=
  O.le_trans _ _ _ h (of_cert K O _ _ _ (O.mul_nonneg _ _ C0 (to_sub K O _ _ (mono K O G S w l χ d r U w0 ri r0 rs r1))) (by lib_ring))

end

end PolyInv

#print axioms PolyInv.same
#print axioms PolyInv.ov
#print axioms PolyInv.sp_ov
#print axioms PolyInv.form
#print axioms PolyInv.form1
#print axioms PolyInv.mono
#print axioms PolyInv.cube
