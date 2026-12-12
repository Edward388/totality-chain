/-
  ns/AgmonCut.lean — T37 (goal G859c2-s3k, piece d4'): from the cut force bound of ns/ForceAgmon to the hypothesis
  Y² ≤ A·(C·Z³) of ns/YoungMixed, over an ordered ring. If
      Y ≤ ι²·(Z + i²A)·(S·Z),   S ≤ c·r,   i·r = 1,   A ≤ F·r²Z,   r²Z ≤ G·A
  (ForceAgmon.force_agmon with r = Kc + 2, i = 1/r, S = 108(Kc+1) + 108(Kc+2) ≤ 216·r, and the dyadic cut of
  ns/AgmonRadius), then
      Y² ≤ A·(((ι²(1 + F)c)²·G)·Z³).
    ia_le, y_le, y_sq
  Lean 4 core plus ns/AgmonChoice, ns/RatModel.
-/
import ns.AgmonChoice
import ns.RatModel

namespace AgmonCut
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGlobal AsumCubic

section Ring
variable {R : Type} (K : CRing R) (O : OrdR K)

/-- i²A ≤ F·Z -/
theorem ia_le (i r A F Z : R) (hir : K.mul i r = K.one) (hA : Le K O.toCone A (K.mul F (K.mul (K.mul r r) Z))) :
    Le K O.toCone (K.mul (K.mul i i) A) (K.mul F Z) := by
  have m := le_mul_nn K O.toCone (K.mul i i) _ _ (O.nn_sq i) hA
  refine le_trans' K O.toCone _ _ _ m (le_of_eq3 K O _ _ ?_)
  rw [show K.mul (K.mul i i) (K.mul F (K.mul (K.mul r r) Z)) = K.mul (K.mul F Z) (K.mul (K.mul i r) (K.mul i r)) by lib_ring,
    hir]
  lib_ring

/-- Y ≤ (ι²(1 + F)c)·r·Z² -/
theorem y_le (Y ι Z A i r S c F : R) (hZ : O.nn Z) (hS : O.nn S) (hF : O.nn F)
    (hY : Le K O.toCone Y (K.mul (K.mul ι ι) (K.mul (K.add Z (K.mul (K.mul i i) A)) (K.mul S Z))))
    (hSc : Le K O.toCone S (K.mul c r)) (hir : K.mul i r = K.one)
    (hA : Le K O.toCone A (K.mul F (K.mul (K.mul r r) Z))) :
    Le K O.toCone Y (K.mul (K.mul (K.mul ι ι) (K.mul (K.add K.one F) c)) (K.mul r (K.mul Z Z))) := by
  have h1 := le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone Z) (ia_le K O i r A F Z hir hA)
  have m1 := le_mul_nn K O.toCone (K.mul (K.mul ι ι) (K.mul S Z)) _ _ (O.nn_mul _ _ (O.nn_sq ι) (O.nn_mul _ _ hS hZ)) h1
  have hFZ : O.nn (K.add Z (K.mul F Z)) := O.nn_add _ _ hZ (O.nn_mul _ _ hF hZ)
  have m2 := le_mul_nn K O.toCone (K.mul (K.mul ι ι) (K.mul (K.add Z (K.mul F Z)) Z)) _ _
    (O.nn_mul _ _ (O.nn_sq ι) (O.nn_mul _ _ hFZ hZ)) hSc
  exact le_trans' K O.toCone _ _ _ hY (le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by lib_ring))
    (le_trans' K O.toCone _ _ _ m1 (le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by lib_ring))
      (le_trans' K O.toCone _ _ _ m2 (le_of_eq3 K O _ _ (by lib_ring))))))

/-- **Y² ≤ A·(((ι²(1 + F)c)²·G)·Z³).** -/
theorem y_sq (Y ι Z A i r S c F G : R) (hYn : O.nn Y) (hZ : O.nn Z) (hS : O.nn S) (hF : O.nn F) (hc : O.nn c)
    (hr : O.nn r)
    (hY : Le K O.toCone Y (K.mul (K.mul ι ι) (K.mul (K.add Z (K.mul (K.mul i i) A)) (K.mul S Z))))
    (hSc : Le K O.toCone S (K.mul c r)) (hir : K.mul i r = K.one)
    (hA : Le K O.toCone A (K.mul F (K.mul (K.mul r r) Z))) (hG : Le K O.toCone (K.mul (K.mul r r) Z) (K.mul G A)) :
    Le K O.toCone (K.mul Y Y)
      (K.mul A (K.mul (K.mul (K.mul (K.mul (K.mul ι ι) (K.mul (K.add K.one F) c)) (K.mul (K.mul ι ι) (K.mul (K.add K.one F) c))) G)
        (K.mul Z (K.mul Z Z)))) := by
  have hB : O.nn (K.mul (K.mul ι ι) (K.mul (K.add K.one F) c)) :=
    O.nn_mul _ _ (O.nn_sq ι) (O.nn_mul _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) hF) hc)
  have q1 := AgmonChoice.sq_mono K O _ _ hYn (O.nn_mul _ _ hB (O.nn_mul _ _ hr (O.nn_sq Z)))
    (y_le K O Y ι Z A i r S c F hZ hS hF hY hSc hir hA)
  have q2 := le_mul_nn K O.toCone
    (K.mul (K.mul (K.mul (K.mul ι ι) (K.mul (K.add K.one F) c)) (K.mul (K.mul ι ι) (K.mul (K.add K.one F) c)))
      (K.mul Z (K.mul Z Z))) _ _ (O.nn_mul _ _ (O.nn_sq _) (O.nn_mul _ _ hZ (O.nn_sq Z))) hG
  exact le_trans' K O.toCone _ _ _ q1 (le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by lib_ring))
    (le_trans' K O.toCone _ _ _ q2 (le_of_eq3 K O _ _ (by lib_ring))))

end Ring

end AgmonCut

#print axioms AgmonCut.ia_le
#print axioms AgmonCut.y_le
#print axioms AgmonCut.y_sq
