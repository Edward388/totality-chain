/-
  ns/RootYoung.lean — T37 (goal G859c2b2, piece c): root-free Young inequalities over an ordered field, for absorbing
  the Agmon force terms into the dissipation. For a, D, T ≥ 0:
    root2   T² ≤ 4aD   ⇒  T ≤ a + D        ((a + D)² − 4aD = (a − D)²)
    root4   T⁴ ≤ 4a³D  ⇒  T ≤ a + D        ((a + D)⁴ − 4a³D = a⁴ + 6a²D² + 4aD³ + D⁴)
  Use: both Agmon terms x³Z² and xZA satisfy T⁴ ≤ c·Z⁵B³ once x⁴Z ≲ B and A² ≤ ZB; with a = εB this gives
  T ≤ εB + c Z⁵/(4ε³), the H² step with an additive constant.

  Lean 4 core plus ns/DyadicSmallGlobal, ns/DyadicLarge.
-/
import ns.DyadicSmallGlobal
import ns.DyadicLarge
import ns.RatModel

namespace RootYoung
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

def four : R := K.add (K.add K.one K.one) (K.add K.one K.one)

theorem four_nn : O.nn (four K) :=
  O.nn_add _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)) (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone))

/-- **T² ≤ 4aD ⇒ T ≤ a + D** -/
theorem root2 (a D T : R) (ha : O.nn a) (hD : O.nn D)
    (h : Le K O.toCone (K.mul T T) (K.mul (four K) (K.mul a D))) : Le K O.toCone T (K.add a D) := by
  have hq : O.nn (K.add a D) := O.nn_add _ _ ha hD
  have e : K.mul (K.add a D) (K.add a D)
      = K.add (K.mul (four K) (K.mul a D)) (K.mul (K.add a (K.neg D)) (K.add a (K.neg D))) := by
    unfold four; lib_ring
  have h2 : Le K O.toCone (K.mul T T) (K.mul (K.add a D) (K.add a D)) := by
    rw [e]; exact le_trans' K O.toCone _ _ _ h ⟨_, O.nn_sq _, rfl⟩
  exact le_of_sq_le K O T (K.add a D) hq h2

/-- **T⁴ ≤ 4a³D ⇒ T ≤ a + D** -/
theorem root4 (a D T : R) (ha : O.nn a) (hD : O.nn D)
    (h : Le K O.toCone (K.mul (K.mul T T) (K.mul T T)) (K.mul (four K) (K.mul (K.mul (K.mul a a) a) D))) :
    Le K O.toCone T (K.add a D) := by
  have hq : O.nn (K.add a D) := O.nn_add _ _ ha hD
  have hq2 : O.nn (K.mul (K.add a D) (K.add a D)) := O.nn_sq _
  have rest : O.nn (K.add (K.add (K.mul (K.mul a a) (K.mul a a))
      (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (K.mul a a) (K.mul D D))))
      (K.add (K.mul (four K) (K.mul a (K.mul (K.mul D D) D))) (K.mul (K.mul D D) (K.mul D D)))) := by
    have n2 : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
    exact O.nn_add _ _ (O.nn_add _ _ (O.nn_mul _ _ (O.nn_sq _) (O.nn_sq _))
        (O.nn_mul _ _ (O.nn_add _ _ (four_nn K O) n2) (O.nn_mul _ _ (O.nn_sq _) (O.nn_sq _))))
      (O.nn_add _ _ (O.nn_mul _ _ (four_nn K O) (O.nn_mul _ _ ha (O.nn_mul _ _ (O.nn_sq _) hD)))
        (O.nn_mul _ _ (O.nn_sq _) (O.nn_sq _)))
  have e : K.mul (K.mul (K.add a D) (K.add a D)) (K.mul (K.add a D) (K.add a D))
      = K.add (K.mul (four K) (K.mul (K.mul (K.mul a a) a) D)) (K.add (K.add (K.mul (K.mul a a) (K.mul a a))
      (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (K.mul a a) (K.mul D D))))
      (K.add (K.mul (four K) (K.mul a (K.mul (K.mul D D) D))) (K.mul (K.mul D D) (K.mul D D)))) := by
    unfold four; lib_ring
  have h4 : Le K O.toCone (K.mul (K.mul T T) (K.mul T T))
      (K.mul (K.mul (K.add a D) (K.add a D)) (K.mul (K.add a D) (K.add a D))) := by
    rw [e]; exact le_trans' K O.toCone _ _ _ h ⟨_, rest, rfl⟩
  have h2 := le_of_sq_le K O (K.mul T T) (K.mul (K.add a D) (K.add a D)) hq2 h4
  exact le_of_sq_le K O T (K.add a D) hq h2

end Gen

end RootYoung

#print axioms RootYoung.four_nn
#print axioms RootYoung.root2
#print axioms RootYoung.root4
