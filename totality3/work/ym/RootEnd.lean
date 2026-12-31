/-
  ym/RootEnd — T45, CL1-b3 (Band0, region of BandP, step 47m-11p): the average over the constant rotations is made once, at the end of the path.
  V is the kernel of one step in which the gauge transformation is 1 at the root, G g is the rotation of a point by the constant g, W(x, y) = Σ_g u(g) V(x, G_g y).
  V does not change if both points are rotated, and the sums over the points and over g are invariant, asked only for the integrands made of V.
    eqv      the powers of V do not change if both points are rotated
    ends     **W^n(x, y) = Σ_g u(g) V^n(x, G_g y)**
    cross    **if V₁^n(y, G_g z) V₁^n(o, G_h z₀) ≤ ρ B(y, G_h z₀) B(o, G_g z) for all g, h, then the averages satisfy the same inequality**
  In the quadratic form of a step the constant rotation at the root is a direction in which the form is 0 (ym/StepPt); with the root fixed it is not there.
  Finite sums over an ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.StepPt

namespace RootEnd

open YMChain UVRec GaussSum CellLoss PathShift GroupMv PairCube CubeMono OrbitCell

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {A H : Type} (w : A → R) (l : List A) (u : H → R) (m : List H) (V : A → A → R) (G : H → A → A) (mu : H → H → H)

/-- the average over the rotations of the last point -/
def Av (F : A → A → R) (x y : A) : R := I K u m (fun g => F x (G g y))

variable (hV : ∀ g x y, V (G g x) (G g y) = V x y) (hG : ∀ g h y, G g (G h y) = G (mu g h) y)
  (hI : ∀ n g x y, I K w l (fun z => K.mul (V x (G g z)) (pow K w V l n (G g z) y)) = I K w l (fun z => K.mul (V x z) (pow K w V l n z y)))
  (hJ : ∀ n g x y, I K u m (fun h => pow K w V l n x (G (mu g h) y)) = I K u m (fun h => pow K w V l n x (G h y)))

include hV hI in
/-- **the powers of the kernel of one step** -/
theorem eqv : ∀ n g x y, pow K w V l n (G g x) (G g y) = pow K w V l n x y
  | 0, g, x, y => hV g x y
  | n + 1, g, x, y => by
    rw [PowSym.pow_s, PowSym.pow_s, ← hI n g (G g x) (G g y)]
    exact I_cg K w l _ _ (fun z => by rw [hV, eqv n g z y])

include hV hG hI hJ in
/-- **the average at the end** -/
theorem ends (u1 : ∀ c, I K u m (fun _ => c) = c) : ∀ n x y, pow K w (Av K u m G V) l n x y = Av K u m G (pow K w V l n) x y
  | 0, _, _ => rfl
  | n + 1, x, y => by
    have e1 : pow K w (Av K u m G V) l (n + 1) x y = I K w l (fun z => I K u m (fun g => I K u m (fun h => K.mul (V x (G g z)) (pow K w V l n (G g z) (G (mu g h) y))))) := by
      rw [PowSym.pow_s]
      refine I_cg K w l _ _ (fun z => ?_)
      rw [ends u1 n z y]
      show K.mul (I K u m (fun g => V x (G g z))) (I K u m (fun h => pow K w V l n z (G h y))) = _
      rw [K.mul_comm, ← I_c]
      refine I_cg K u m _ _ (fun g => ?_)
      rw [K.mul_comm, ← I_c]
      refine I_cg K u m _ _ (fun h => ?_)
      rw [← hG g h y, eqv K w l V G hV hI n g z (G h y)]
    rw [e1, ← sw2 K w l u m (fun g z => I K u m (fun h => K.mul (V x (G g z)) (pow K w V l n (G g z) (G (mu g h) y))))]
    have e2 : ∀ g, I K w l (fun z => I K u m (fun h => K.mul (V x (G g z)) (pow K w V l n (G g z) (G (mu g h) y)))) = Av K u m G (pow K w V l (n + 1)) x y := fun g => by
      rw [← sw2 K w l u m (fun h z => K.mul (V x (G g z)) (pow K w V l n (G g z) (G (mu g h) y)))]
      refine (I_cg K u m _ (fun h => pow K w V l (n + 1) x (G (mu g h) y)) (fun h => ?_)).trans (hJ (n + 1) g x y)
      rw [PowSym.pow_s]
      exact hI n g x (G (mu g h) y)
    exact (I_cg K u m _ (fun _ => Av K u m G (pow K w V l (n + 1)) x y) e2).trans (u1 _)

/-- the product of two averages -/
theorem prod (F F' : A → A → R) (y z o z0 : A) : K.mul (Av K u m G F y z) (Av K u m G F' o z0) = I K u m (fun g => I K u m (fun h => K.mul (F y (G g z)) (F' o (G h z0)))) := by
  show K.mul (I K u m (fun g => F y (G g z))) (I K u m (fun h => F' o (G h z0))) = _
  rw [K.mul_comm, ← I_c]
  refine I_cg K u m _ _ (fun g => ?_)
  rw [K.mul_comm, ← I_c]

/-- **the cross ratios of the averages** -/
theorem cross (u0 : ∀ g, O.le K.zero (u g)) (F B : A → A → R) (ρ : R) (y z o z0 : A)
    (h : ∀ g g', O.le (K.mul (F y (G g z)) (F o (G g' z0))) (K.mul ρ (K.mul (B y (G g' z0)) (B o (G g z))))) :
    O.le (K.mul (Av K u m G F y z) (Av K u m G F o z0)) (K.mul ρ (K.mul (Av K u m G B y z0) (Av K u m G B o z))) := by
  have e : K.mul ρ (K.mul (Av K u m G B y z0) (Av K u m G B o z)) = I K u m (fun g => I K u m (fun g' => K.mul ρ (K.mul (B y (G g' z0)) (B o (G g z))))) := by
    rw [K.mul_comm (Av K u m G B y z0), prod, ← I_c]
    refine I_cg K u m _ _ (fun g => ?_)
    rw [← I_c]
    exact I_cg K u m _ _ (fun g' => by rw [K.mul_comm (B o (G g z))])
  rw [e, prod]
  exact I_mo K O u m u0 _ _ (fun g => I_mo K O u m u0 _ _ (fun g' => h g g'))

end RootEnd
#print axioms RootEnd.eqv
#print axioms RootEnd.ends
#print axioms RootEnd.prod
#print axioms RootEnd.cross
