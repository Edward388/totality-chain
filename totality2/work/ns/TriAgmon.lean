/-
  ns/TriAgmon.lean — T37 (goal G859c2-s3k, piece b2): the trilinear term in the hypothesis form of ns/YoungCubic, over
  an ordered ring. With X2 = (Σ|û|)² (Wiener norm squared),
      T² ≤ X2·(Z·A)        (ns/TriadLinf.stretch: L^∞ × H¹ × H²)
      X2² ≤ C·(Z·A)        (ns/AgmonOpt.opt at the dyadic cut, or ns/AgmonChoice with ns/AgmonRadius)
  give T⁴ ≤ C·(Z³·A³), the input h4 of YoungCubic.young43.
    tri_agmon
  Lean 4 core plus ns/AgmonChoice.
-/
import ns.AgmonChoice

namespace TriAgmon
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGlobal AsumCubic

section Ring
variable {R : Type} (K : CRing R) (O : OrdR K)

/-- **T² ≤ X2·ZA and X2² ≤ C·ZA ⇒ T⁴ ≤ C·Z³A³.** -/
theorem tri_agmon (T X2 Z A C : R) (hX : O.nn X2) (hZ : O.nn Z) (hA : O.nn A)
    (hT2 : Le K O.toCone (K.mul T T) (K.mul X2 (K.mul Z A)))
    (hX2 : Le K O.toCone (K.mul X2 X2) (K.mul C (K.mul Z A))) :
    Le K O.toCone (K.mul T (K.mul T (K.mul T T))) (K.mul C (K.mul (K.mul Z (K.mul Z Z)) (K.mul A (K.mul A A)))) := by
  have hZA : O.nn (K.mul Z A) := O.nn_mul _ _ hZ hA
  have q1 := AgmonChoice.sq_mono K O _ _ (O.nn_sq T) (O.nn_mul _ _ hX hZA) hT2
  have q2 := le_mul_nn K O.toCone (K.mul (K.mul Z A) (K.mul Z A)) _ _ (O.nn_sq _) hX2
  exact le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by lib_ring))
    (le_trans' K O.toCone _ _ _ q1 (le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by lib_ring))
      (le_trans' K O.toCone _ _ _ q2 (le_of_eq3 K O _ _ (by lib_ring)))))

end Ring

end TriAgmon

#print axioms TriAgmon.tri_agmon
