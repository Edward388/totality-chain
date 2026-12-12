/-
  ns/AgmonChoice.lean — T37 (goal G859c2-s3k, piece b1): choosing the Agmon radius turns a split bound into the
  hypothesis of ns/YoungCubic, over an ordered ring without zero divisors (no square roots). If for a radius R ≠ 0
      T²·R ≤ c·(R²Z + A)·Z·A        (low modes |k| ≤ R by H¹, high modes by H²)
  and R is chosen with R²Z ≤ A ≤ F·R²Z (a dyadic choice gives F = 4), then
      T⁴ ≤ (3 + F)·c²·Z³·A³,
  i.e. T ≤ ((3 + F)c²)^{1/4} Z^{3/4} A^{3/4}, the 3D Ladyzhenskaya shape.
    sq_mono, split_sq, agmon_choice
  Lean 4 core plus ns/YoungCubic.
-/
import ns.YoungCubic

namespace AgmonChoice
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGlobal AsumCubic

section Ring
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem sq_mono (x y : R) (hx : O.nn x) (hy : O.nn y) (h : Le K O.toCone x y) :
    Le K O.toCone (K.mul x x) (K.mul y y) := by
  have m1 := le_mul_nn K O.toCone x _ _ hx h
  have m2 := le_mul_nn K O.toCone y _ _ hy h
  exact le_trans' K O.toCone _ _ _ m1 (le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by lib_ring)) m2)

/-- (R²Z + A)² ≤ (3 + F)·R²·A·Z when R²Z ≤ A ≤ F·R²Z. -/
theorem split_sq (r Z A F : R) (hZ : O.nn Z) (hA : O.nn A)
    (hlo : Le K O.toCone (K.mul (K.mul r r) Z) A) (hhi : Le K O.toCone A (K.mul F (K.mul (K.mul r r) Z))) :
    Le K O.toCone (K.mul (K.add (K.mul (K.mul r r) Z) A) (K.add (K.mul (K.mul r r) Z) A))
      (K.mul (K.add (K.add (K.add K.one K.one) K.one) F) (K.mul (K.mul r r) (K.mul A Z))) := by
  have hr2Z : O.nn (K.mul (K.mul r r) Z) := O.nn_mul _ _ (O.nn_sq r) hZ
  have t1 := le_mul_nn K O.toCone (K.mul (K.mul r r) Z) _ _ hr2Z hlo
  have t4 := le_mul_nn K O.toCone A _ _ hA hhi
  have s := le_add' K O.toCone _ _ _ _ (le_add' K O.toCone _ _ _ _ t1
    (le_refl' K O.toCone (K.add (K.mul (K.mul (K.mul r r) Z) A) (K.mul A (K.mul (K.mul r r) Z))))) t4
  exact le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by lib_ring))
    (le_trans' K O.toCone _ _ _ s (le_of_eq3 K O _ _ (by lib_ring)))

/-- **The radius choice: T⁴ ≤ (3 + F)·c²·Z³·A³.** -/
theorem agmon_choice (r Z A F c T : R) (hr0 : r ≠ K.zero) (hr : O.nn r) (hZ : O.nn Z) (hA : O.nn A)
    (hc : O.nn c)
    (hlo : Le K O.toCone (K.mul (K.mul r r) Z) A) (hhi : Le K O.toCone A (K.mul F (K.mul (K.mul r r) Z)))
    (hsplit : Le K O.toCone (K.mul (K.mul T T) r)
      (K.mul c (K.mul (K.add (K.mul (K.mul r r) Z) A) (K.mul Z A)))) :
    Le K O.toCone (K.mul T (K.mul T (K.mul T T)))
      (K.mul (K.mul (K.add (K.add (K.add K.one K.one) K.one) F) (K.mul c c))
        (K.mul (K.mul Z (K.mul Z Z)) (K.mul A (K.mul A A)))) := by
  have hS : O.nn (K.add (K.mul (K.mul r r) Z) A) := O.nn_add _ _ (O.nn_mul _ _ (O.nn_sq r) hZ) hA
  have hR : O.nn (K.mul c (K.mul (K.add (K.mul (K.mul r r) Z) A) (K.mul Z A))) :=
    O.nn_mul _ _ hc (O.nn_mul _ _ hS (O.nn_mul _ _ hZ hA))
  have q1 := sq_mono K O _ _ (O.nn_mul _ _ (O.nn_sq T) hr) hR hsplit
  have q2 := le_mul_nn K O.toCone (K.mul (K.mul c (K.mul Z A)) (K.mul c (K.mul Z A))) _ _
    (O.nn_sq _) (split_sq K O r Z A F hZ hA hlo hhi)
  have q : Le K O.toCone (K.mul (K.mul r r) (K.mul T (K.mul T (K.mul T T))))
      (K.mul (K.mul r r) (K.mul (K.mul (K.add (K.add (K.add K.one K.one) K.one) F) (K.mul c c))
        (K.mul (K.mul Z (K.mul Z Z)) (K.mul A (K.mul A A))))) :=
    le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by lib_ring))
      (le_trans' K O.toCone _ _ _ q1 (le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by lib_ring))
        (le_trans' K O.toCone _ _ _ q2 (le_of_eq3 K O _ _ (by lib_ring)))))
  have hrr0 : K.mul r r ≠ K.zero := fun h => by
    cases O.noZD _ _ h with
    | inl h0 => exact hr0 h0
    | inr h0 => exact hr0 h0
  exact le_of_mul_le K O (K.mul r r) _ _ (O.nn_sq r) hrr0 q

end Ring

end AgmonChoice

#print axioms AgmonChoice.sq_mono
#print axioms AgmonChoice.split_sq
#print axioms AgmonChoice.agmon_choice
