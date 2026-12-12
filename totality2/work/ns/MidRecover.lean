/-
  ns/MidRecover.lean — T37 cycle 753 (goal G466): recovering a_{t+1} from the midpoint sum s = a_{t+1} + a_t and
  the step, mode by mode, over any ring with a positive cone (ℚ included):
    4·a_{t+1}(n)² ≤ 2 s_n² + 4 h² (ν² k_n² s_n² + N_n²)
  where the CN step reads a_{t+1}(n) − a_t(n) = h(−ν k_n s_n + N_n) (N_n = dyN for the dyadic model).

  Lean 4 core plus ns/DyadicLarge (le_add'), NSChain (Cone, Le), lib/RingTac (lib_ring).
    sq_add_le   (x + y)² ≤ 2x² + 2y²
    le_two_mul  x ≤ y, c ≥ 0 ⇒ c·x ≤ c·y
    recover     the inequality above
-/
import ns.DyadicLarge
import lib.RingTac

namespace MidRecover
open DetChain NSChain LibRing DyadicLarge

section Gen
variable {R : Type} (K : CRing R) (P : Cone K)

def two (x : R) : R := K.add x x

theorem sq_add_le (x y : R) :
    Le K P (K.mul (K.add x y) (K.add x y)) (K.add (two K (K.mul x x)) (two K (K.mul y y))) :=
  ⟨K.mul (K.add x (K.neg y)) (K.add x (K.neg y)), P.nn_sq _, by unfold two; lib_ring⟩

theorem le_two_mul (c x y : R) (hc : P.nn c) (h : Le K P x y) : Le K P (K.mul c x) (K.mul c y) := by
  cases h with
  | intro d hd => exact ⟨K.mul c d, P.nn_mul _ _ hc hd.1, by rw [← hd.2]; lib_ring⟩

theorem recover (a a' k Nn : R) (h nu : R)
    (step : K.add a' (K.neg a) = K.mul h (K.add (K.neg (K.mul nu (K.mul k (K.add a' a)))) Nn)) :
    Le K P (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul a' a'))
      (K.add (two K (K.mul (K.add a' a) (K.add a' a)))
        (two K (two K (K.mul (K.mul h h)
          (K.add (K.mul (K.mul nu nu) (K.mul (K.mul k k) (K.mul (K.add a' a) (K.add a' a)))) (K.mul Nn Nn)))))) := by
  -- 2a' = s + Δ with Δ = a' − a = h(−ν k s + N)
  have e1 : K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul a' a')
      = K.mul (K.add (K.add a' a) (K.add a' (K.neg a))) (K.add (K.add a' a) (K.add a' (K.neg a))) := by lib_ring
  rw [e1]
  have l1 := sq_add_le K P (K.add a' a) (K.add a' (K.neg a))
  apply le_trans' K P _ _ _ l1
  apply le_add' K P _ _ _ _ (le_refl' K P _)
  unfold two
  rw [step]
  -- Δ² = h² (−ν k s + N)² ≤ h² · 2 (ν²k²s² + N²)
  have l2 := sq_add_le K P (K.neg (K.mul nu (K.mul k (K.add a' a)))) Nn
  have l3 := le_two_mul K P (K.mul h h) _ _ (P.nn_sq h) l2
  have l4 := le_add' K P _ _ _ _ l3 l3
  have e2 : K.mul (K.mul h (K.add (K.neg (K.mul nu (K.mul k (K.add a' a)))) Nn))
      (K.mul h (K.add (K.neg (K.mul nu (K.mul k (K.add a' a)))) Nn))
      = K.mul (K.mul h h) (K.mul (K.add (K.neg (K.mul nu (K.mul k (K.add a' a)))) Nn)
          (K.add (K.neg (K.mul nu (K.mul k (K.add a' a)))) Nn)) := by lib_ring
  rw [e2]
  have e3 : K.add (K.mul (K.mul h h) (K.add (two K (K.mul (K.neg (K.mul nu (K.mul k (K.add a' a))))
        (K.neg (K.mul nu (K.mul k (K.add a' a)))))) (two K (K.mul Nn Nn))))
      (K.mul (K.mul h h) (K.add (two K (K.mul (K.neg (K.mul nu (K.mul k (K.add a' a))))
        (K.neg (K.mul nu (K.mul k (K.add a' a)))))) (two K (K.mul Nn Nn))))
      = K.add (K.add (K.mul (K.mul h h) (K.add (K.mul (K.mul nu nu) (K.mul (K.mul k k) (K.mul (K.add a' a) (K.add a' a)))) (K.mul Nn Nn)))
          (K.mul (K.mul h h) (K.add (K.mul (K.mul nu nu) (K.mul (K.mul k k) (K.mul (K.add a' a) (K.add a' a)))) (K.mul Nn Nn))))
        (K.add (K.mul (K.mul h h) (K.add (K.mul (K.mul nu nu) (K.mul (K.mul k k) (K.mul (K.add a' a) (K.add a' a)))) (K.mul Nn Nn)))
          (K.mul (K.mul h h) (K.add (K.mul (K.mul nu nu) (K.mul (K.mul k k) (K.mul (K.add a' a) (K.add a' a)))) (K.mul Nn Nn)))) := by
    unfold two; lib_ring
  unfold two at l4
  unfold two at e3
  rw [e3] at l4
  exact l4

end Gen

end MidRecover

#print axioms MidRecover.sq_add_le
#print axioms MidRecover.le_two_mul
#print axioms MidRecover.recover
