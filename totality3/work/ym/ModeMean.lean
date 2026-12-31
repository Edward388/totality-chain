/-
  ym/ModeMean — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-16v): the ratio of ym/GoodAve for one Gaussian mode.
  The first and the last steps of one mode have the kernel exp(−(α (y² + z²) − β y z)), the steps between exp(−(α' (z² + z'²) − β' z z')); the closed path
  y → z → z' → y has the weight exp(−F/2), F the form below.
    ident    2 (α (y² + z²) − β y z) = (2 α + β) (y² + z²) − β (y + z)²: so the kernel is a product u(y) W(z) times G = exp(β (y + z)²/2), and G ≥ 1
    form     **β (y + z)² ≤ 4 ε F when 0 ≤ β ≤ 2 ε α, 2 ε ≤ 1 and 0 ≤ β' ≤ 2 α'**
    pos      F ≥ α (y² + z²) under the same conditions
  So G is at most exp(4 ε F/2), and the mean of G is at most the sum of exp(−(1 − 4 ε) F/2) over that of exp(−F/2), for three variables: the excess of one mode is
  of the order ε, the ratio β/(2 α), which falls exponentially in the frequency times the number of the first steps.
  Inequalities of forms only: the sums over the variables, the product over the modes and the comparison of the slice with modes are not carried out here, and
  GoodAve.MeanG stays open.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.UVRec

namespace ModeMean

open YMChain UVRec

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- twice the exponent of the closed path y → z → z' → y -/
def F (α β α' β' y z z' : R) : R :=
  K.add (K.add (K.mul (K.add (K.add α α) (K.add α α)) (K.mul y y)) (K.mul (K.add (K.add α α) (K.add α' α')) (K.add (K.mul z z) (K.mul z' z'))))
    (K.neg (K.add (K.mul (K.add β β) (K.mul y (K.add z z'))) (K.mul (K.add β' β') (K.mul z z'))))

theorem ident (α β y z : R) :
    K.add (K.add (K.mul α (K.add (K.mul y y) (K.mul z z))) (K.neg (K.mul β (K.mul y z)))) (K.add (K.mul α (K.add (K.mul y y) (K.mul z z))) (K.neg (K.mul β (K.mul y z)))) =
      K.add (K.mul (K.add (K.add α α) β) (K.add (K.mul y y) (K.mul z z))) (K.neg (K.mul β (K.mul (K.add y z) (K.add y z)))) := by lib_ring

variable (α β α' β' ε : R) (a0 : O.le K.zero α) (b0 : O.le K.zero β) (b0' : O.le K.zero β') (sq : ∀ x : R, O.le K.zero (K.mul x x))
  (hβ : O.le β (K.mul (K.add ε ε) α)) (hε : O.le (K.add ε ε) K.one) (hβ' : O.le β' (K.add α' α'))

include a0 b0 b0' sq hβ hε hβ' in
theorem pos (y z z' : R) : O.le (K.mul α (K.add (K.mul y y) (K.mul z z))) (F K α β α' β' y z z') := by
  have d0 : O.le K.zero (K.add α (K.neg β)) := by
    refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ hβ) (O.mul_nonneg _ _ (to_sub K O _ _ hε) a0)) ?_
    lib_ring
  have g0 := to_sub K O _ _ hβ'
  have p1 := O.mul_nonneg _ _ (nn_add K O _ _ a0 (nn_add K O _ _ d0 d0)) (sq y)
  have p2 := O.mul_nonneg _ _ (nn_add K O _ _ d0 g0) (sq z)
  have p3 := O.mul_nonneg _ _ (nn_add K O _ _ a0 (nn_add K O _ _ d0 g0)) (sq z')
  have p4 := O.mul_nonneg _ _ b0 (nn_add K O _ _ (sq (K.add y (K.neg z))) (sq (K.add y (K.neg z'))))
  have p5 := O.mul_nonneg _ _ b0' (sq (K.add z (K.neg z')))
  refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ p1 p2) (nn_add K O _ _ p3 (nn_add K O _ _ p4 p5))) ?_
  unfold F
  lib_ring

include a0 b0 b0' sq hβ hε hβ' in
/-- **the exponent of the ratio is a small part of the exponent of the path** -/
theorem form (e0 : O.le K.zero ε) (y z z' : R) :
    O.le (K.mul β (K.mul (K.add y z) (K.add y z))) (K.mul (K.add (K.add ε ε) (K.add ε ε)) (F K α β α' β' y z z')) := by
  have e4 := nn_add K O _ _ (nn_add K O _ _ e0 e0) (nn_add K O _ _ e0 e0)
  have p := O.mul_nonneg _ _ e4 (to_sub K O _ _ (pos K O α β α' β' ε a0 b0 b0' sq hβ hε hβ' y z z'))
  have r := O.mul_nonneg _ _ (to_sub K O _ _ hβ) (nn_add K O _ _ (sq y) (sq z))
  have s := O.mul_nonneg _ _ b0 (sq (K.add y (K.neg z)))
  refine of_cert K O _ _ _ (nn_add K O _ _ p (nn_add K O _ _ (nn_add K O _ _ r r) s)) ?_
  generalize F K α β α' β' y z z' = f
  lib_ring

end ModeMean
#print axioms ModeMean.ident
#print axioms ModeMean.pos
#print axioms ModeMean.form
