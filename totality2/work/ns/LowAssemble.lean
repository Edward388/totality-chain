/-
  ns/LowAssemble.lean — T37 cycle 839 (goal G549): the scalar assembly for the CFL version of the weighted
  semi-implicit bound, over any ordered ring without zero divisors (ℚ included): from
    (i)  (E' − E) + 2G' ≤ 2hB + D + hX          (SemiWStep2)
    (ii) 8D ≤ 2G' + 2G + 16q                     (LowStep summed)
  follows  4E' + 7G' ≤ 4E + G + 4(2hB + hX + 2q)  — the hypothesis of TwoLevel with R = 2hB + hX + 2q.

  Lean 4 core plus ns/SemiGlobal (halve), ns/RatModel (nn_one'), ns/DyadicLarge, lib/RingTac.
-/
import ns.SemiGlobal

namespace LowAssemble
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge SemiGlobal RatModel

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)
include O

def m2 (y : R) : R := K.add y y
def m4 (y : R) : R := m2 K (m2 K y)
def m8 (y : R) : R := m2 K (m4 K y)

theorem low_assemble (h10 : K.one ≠ K.zero) (E E' G G' B D X q h : R)
    (i1 : Le K O.toCone (K.add (K.add E' (K.neg E)) (m2 K G')) (K.add (K.add (K.mul (m2 K h) B) D) (K.mul h X)))
    (i2 : Le K O.toCone (m8 K D) (K.add (K.add (m2 K G') (m2 K G)) (m8 K (m2 K q)))) :
    Le K O.toCone (K.add (m4 K E') (K.add (m4 K G') (K.add (m2 K G') G')))
      (K.add (K.add (m4 K E) G) (m4 K (K.add (K.add (K.mul (m2 K h) B) (K.mul h X)) (m2 K q)))) := by
  -- 8·(i): 8E' − 8E + 16G' ≤ 16hB + 8D + 8hX ≤ 16hB + 2G' + 2G + 16q + 8hX
  have s8 := le_mul_nn K O.toCone (m8 K K.one) _ _ (by unfold m8 m4 m2; exact O.nn_add _ _ (O.nn_add _ _ (O.nn_add _ _ (nn_one' K O.toCone) (nn_one' K O.toCone)) (O.nn_add _ _ (nn_one' K O.toCone) (nn_one' K O.toCone))) (O.nn_add _ _ (O.nn_add _ _ (nn_one' K O.toCone) (nn_one' K O.toCone)) (O.nn_add _ _ (nn_one' K O.toCone) (nn_one' K O.toCone)))) i1
  have s := le_trans' K O.toCone _ _ _ s8
    (show Le K O.toCone (K.mul (m8 K K.one) (K.add (K.add (K.mul (m2 K h) B) D) (K.mul h X)))
      (K.add (K.add (K.add (m2 K G') (m2 K G)) (m8 K (m2 K q))) (K.mul (m8 K K.one) (K.add (K.mul (m2 K h) B) (K.mul h X)))) from by
      have := le_add' K O.toCone _ _ _ _ i2 (le_refl' K O.toCone (K.mul (m8 K K.one) (K.add (K.mul (m2 K h) B) (K.mul h X))))
      have e : K.mul (m8 K K.one) (K.add (K.add (K.mul (m2 K h) B) D) (K.mul h X))
          = K.add (m8 K D) (K.mul (m8 K K.one) (K.add (K.mul (m2 K h) B) (K.mul h X))) := by unfold m8 m4 m2; lib_ring
      rw [e]; exact this)
  -- rearrange into 2·(target) ≤ 2·(rhs) + 0, then halve
  have H : Le K O.toCone (K.add (m4 K E') (K.add (m4 K G') (K.add (m2 K G') G')))
      (K.add (K.add (K.add (m4 K E) G) (m4 K (K.add (K.add (K.mul (m2 K h) B) (K.mul h X)) (m2 K q)))) K.zero) := by
    apply halve K O h10 _ _ K.zero O.nn_zero
    cases s with
    | intro d hd =>
      refine ⟨d, hd.1, ?_⟩
      have e1 : K.add (K.add (K.add (m4 K E') (K.add (m4 K G') (K.add (m2 K G') G')))
          (K.add (m4 K E') (K.add (m4 K G') (K.add (m2 K G') G')))) d
          = K.add (K.add (K.add (K.mul (m8 K K.one) (K.add (K.add E' (K.neg E)) (m2 K G'))) d) (m8 K E)) (K.neg (m2 K G')) := by
        unfold m8 m4 m2; lib_ring
      rw [e1, hd.2]; unfold m8 m4 m2; lib_ring
  rw [show K.add (K.add (K.add (m4 K E) G) (m4 K (K.add (K.add (K.mul (m2 K h) B) (K.mul h X)) (m2 K q)))) K.zero
    = K.add (K.add (m4 K E) G) (m4 K (K.add (K.add (K.mul (m2 K h) B) (K.mul h X)) (m2 K q))) by lib_ring] at H
  exact H

end Gen

end LowAssemble

#print axioms LowAssemble.low_assemble
