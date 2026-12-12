/-
  ns/YoungMixed.lean — T37 (goal G859c2-s3k, piece c1): Young's inequality without square roots for the mixed trilinear
  term of the explicit step (new state a', nonlinearity at the old state a), over an ordered ring. With
      T² ≤ A'·Y      (Cauchy–Schwarz: T = Σ w a'·N(a), A' = Σ w²|a'|², Y = Σ|N(a)|² ≤ X(a)²·Z)
      Y² ≤ A·(C·Z³)  (Y = X²Z and the Agmon bound X⁴ ≤ C·Z·A)
  one gets, for every μ and every λ ≥ 0,
      (λ+λ)(μ+μ)·T ≤ (λ+λ)μ²·A' + λ²·A + C·Z³,
  so both A' (new time) and A (old time) are absorbed by the dissipation and only C·Z³ remains.
    amgm_sq, mixed_young
  Lean 4 core plus ns/SqRoot, ns/YoungCubic.
-/
import ns.SqRoot
import ns.YoungCubic

namespace YoungMixed
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge AsumCubic

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

/-- **T² ≤ a·b ⇒ 2μ·T ≤ μ²·a + b** (a, b ≥ 0, any μ). -/
theorem amgm_sq (T a b μ : R) (ha : O.nn a) (hb : O.nn b)
    (hT : Le K O.toCone (K.mul T T) (K.mul a b)) :
    Le K O.toCone (K.mul (K.add μ μ) T) (K.add (K.mul (K.mul μ μ) a) b) := by
  obtain ⟨e0, he0, hE⟩ := hT
  have hv : O.nn (K.add (K.mul (K.mul μ μ) a) b) := O.nn_add _ _ (O.nn_mul _ _ (O.nn_sq μ) ha) hb
  apply SqRoot.le_of_sq_le K O _ _ hv
  have h4 : O.nn (K.mul (K.mul (K.add μ μ) (K.add μ μ)) e0) := O.nn_mul _ _ (O.nn_sq _) he0
  refine ⟨K.add (K.mul (K.add (K.mul (K.mul μ μ) a) (K.neg b)) (K.add (K.mul (K.mul μ μ) a) (K.neg b)))
    (K.mul (K.mul (K.add μ μ) (K.add μ μ)) e0), O.nn_add _ _ (O.nn_sq _) h4, ?_⟩
  have l : K.add (K.mul (K.mul (K.add μ μ) T) (K.mul (K.add μ μ) T))
      (K.add (K.mul (K.add (K.mul (K.mul μ μ) a) (K.neg b)) (K.add (K.mul (K.mul μ μ) a) (K.neg b)))
        (K.mul (K.mul (K.add μ μ) (K.add μ μ)) e0))
      = K.add (K.add (K.add (K.mul (K.mul (K.mul μ μ) a) (K.mul (K.mul μ μ) a)) (K.mul b b))
        (K.mul (K.mul (K.add μ μ) (K.add μ μ)) (K.add (K.mul T T) e0)))
        (K.neg (K.mul (K.mul μ μ) (K.add (K.mul a b) (K.mul a b)))) := by lib_ring
  have r : K.mul (K.add (K.mul (K.mul μ μ) a) b) (K.add (K.mul (K.mul μ μ) a) b)
      = K.add (K.add (K.add (K.mul (K.mul (K.mul μ μ) a) (K.mul (K.mul μ μ) a)) (K.mul b b))
        (K.mul (K.mul (K.add μ μ) (K.add μ μ)) (K.mul a b)))
        (K.neg (K.mul (K.mul μ μ) (K.add (K.mul a b) (K.mul a b)))) := by lib_ring
  rw [l, r, hE]

/-- **The mixed step: (λ+λ)(μ+μ)·T ≤ (λ+λ)μ²·A' + λ²·A + C·Z³.** -/
theorem mixed_young (T Y A' A Z C μ l : R) (hA' : O.nn A') (hY : O.nn Y) (hA : O.nn A) (hZ : O.nn Z) (hC : O.nn C)
    (hl : O.nn l)
    (hT : Le K O.toCone (K.mul T T) (K.mul A' Y))
    (hYb : Le K O.toCone (K.mul Y Y) (K.mul A (K.mul C (K.mul Z (K.mul Z Z))))) :
    Le K O.toCone (K.mul (K.mul (K.add l l) (K.add μ μ)) T)
      (K.add (K.add (K.mul (K.mul (K.add l l) (K.mul μ μ)) A') (K.mul (K.mul l l) A)) (K.mul C (K.mul Z (K.mul Z Z)))) := by
  have hC3 : O.nn (K.mul C (K.mul Z (K.mul Z Z))) := O.nn_mul _ _ hC (O.nn_mul _ _ hZ (O.nn_mul _ _ hZ hZ))
  have s1 := amgm_sq K O T A' Y μ hA' hY hT
  have s2 := amgm_sq K O Y A _ l hA hC3 hYb
  have m1 := le_mul_nn K O.toCone (K.add l l) _ _ (O.nn_add _ _ hl hl) s1
  have s := le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone (K.mul (K.add l l) (K.mul (K.mul μ μ) A'))) s2
  exact le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by lib_ring))
    (le_trans' K O.toCone _ _ _ m1 (le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by lib_ring))
      (le_trans' K O.toCone _ _ _ s (le_of_eq3 K O _ _ (by lib_ring)))))

end Gen

end YoungMixed

#print axioms YoungMixed.amgm_sq
#print axioms YoungMixed.mixed_young
