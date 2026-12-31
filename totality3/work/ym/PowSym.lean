/-
  ym/PowSym — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 36b): the powers of a symmetric kernel.
    sg     the power of the order m + k + 1 as a sum over the intermediate point
    sy     the powers are symmetric
    pd     **V^T(x,y)² ≤ V^T(x,x) V^T(y,y) for an even number T of steps**, with no positivity of V as a form
  Finite sums over an ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.CubeMono
import ym.TripleE

namespace PowSym

open YMChain UVRec GaussSum CellLoss PathShift CubeMono
variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {A : Type} (w : A → R) (l : List A) (V : A → A → R)

theorem pow_s (n : Nat) (x y : A) : pow K w V l (n + 1) x y = I K w l (fun z => K.mul (V x z) (pow K w V l n z y)) := rfl

/-- **the intermediate point** -/
theorem sg (k : Nat) : ∀ m x y, pow K w V l (m + k + 1) x y = I K w l (fun z => K.mul (pow K w V l m x z) (pow K w V l k z y))
  | 0, x, y => by
    rw [show 0 + k + 1 = k + 1 by rw [Nat.zero_add]]
    rfl
  | m + 1, x, y => by
    rw [show m + 1 + k + 1 = (m + k + 1) + 1 by lib_nat, pow_s]
    have e1 : ∀ z, K.mul (V x z) (pow K w V l (m + k + 1) z y) = I K w l (fun u => K.mul (V x z) (K.mul (pow K w V l m z u) (pow K w V l k u y))) := fun z => by
      rw [sg k m z y, I_c]
    refine (I_cg K w l _ _ e1).trans ((I_sw K w l (fun z u => K.mul (V x z) (K.mul (pow K w V l m z u) (pow K w V l k u y)))).trans ?_)
    refine I_cg K w l _ _ (fun u => ?_)
    rw [pow_s, K.mul_comm (I K w l (fun z => K.mul (V x z) (pow K w V l m z u))), ← I_c]
    refine I_cg K w l _ _ (fun z => ?_)
    generalize pow K w V l m z u = p
    generalize pow K w V l k u y = q
    generalize V x z = r
    lib_ring

variable (sV : ∀ x y, V x y = V y x)

include sV in
/-- **the powers are symmetric** -/
theorem sy : ∀ n x y, pow K w V l n x y = pow K w V l n y x
  | 0, x, y => sV x y
  | n + 1, x, y => by
    rw [pow_s]
    refine Eq.trans ?_ (sg K w l V 0 n y x).symm
    refine I_cg K w l _ _ (fun z => ?_)
    show K.mul (V x z) (pow K w V l n z y) = K.mul (pow K w V l n y z) (V z x)
    rw [sV x z, sy n z y, K.mul_comm]

include sV in
/-- **the inequality of Cauchy and Schwarz for an even number of steps** -/
theorem pd (rt : Rt K O) (h1 : O.le K.zero K.one) (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y)) (m : Nat) (x y : A) :
    O.le (K.mul (pow K w V l (m + m + 1) x y) (pow K w V l (m + m + 1) x y)) (K.mul (pow K w V l (m + m + 1) x x) (pow K w V l (m + m + 1) y y)) := by
  have P := pow_nn K O w V l w0 V0 m
  have s := sy K w l V sV m
  have c := cs_ab K O rt K.one h1 (fun z => K.mul (w z) (K.mul (pow K w V l m x z) (pow K w V l m z y))) (fun z => K.mul (w z) (K.mul (pow K w V l m x z) (pow K w V l m z x)))
    (fun z => K.mul (w z) (K.mul (pow K w V l m y z) (pow K w V l m z y))) (fun z => O.mul_nonneg _ _ (w0 z) (O.mul_nonneg _ _ (P _ _) (P _ _))) (fun z => O.mul_nonneg _ _ (w0 z) (O.mul_nonneg _ _ (P _ _) (P _ _)))
    (fun z => O.mul_nonneg _ _ (w0 z) (O.mul_nonneg _ _ (P _ _) (P _ _))) (fun z => TripleE.le_of_eq' K O _ _ (by
      show K.mul K.one (K.mul (K.mul (w z) (K.mul (pow K w V l m x z) (pow K w V l m z y))) (K.mul (w z) (K.mul (pow K w V l m x z) (pow K w V l m z y)))) =
        K.mul (K.mul (w z) (K.mul (pow K w V l m x z) (pow K w V l m z x))) (K.mul (w z) (K.mul (pow K w V l m y z) (pow K w V l m z y)))
      rw [s z x, s y z]
      generalize pow K w V l m x z = p
      generalize pow K w V l m z y = q
      generalize w z = r
      lib_ring)) l
  rw [K.one_mul] at c
  rw [sg K w l V m m x y, sg K w l V m m x x, sg K w l V m m y y]
  exact c

end PowSym

#print axioms PowSym.sg
#print axioms PowSym.sy
#print axioms PowSym.pd
