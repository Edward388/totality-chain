/-
  ns/ForcedDamp.lean — T37 cycle 809 (goal G521): mode damping of the semi-implicit step with forcing, over any
  ring with a positive cone (ℚ included): with x ≥ 0 and a' − a = −x(a' + a) + h f,
    (1 + x)²·a'² ≤ 2(1 + x)²·a² + 2h²f².
  High modes (large x = hνk) are slaved to the forcing: a'² ≤ 2a² + 2h²f²/(1 + x)².

  Lean 4 core plus ns/ForcedCN (lin form), ns/MidRecover (sq_add_le, two), lib/RingTac.
    forced_form   (1 + x)a' = (1 − x)a + h f
    forced_damp   the inequality
-/
import ns.ForcedCN
import ns.MidRecover

namespace ForcedDamp
open DetChain NSChain LibRing DyadicLarge MidRecover

section Gen
variable {R : Type} (K : CRing R) (P : Cone K)

theorem forced_form (a a' x hf : R) (st : K.add a' (K.neg a) = K.add (K.neg (K.mul x (K.add a' a))) hf) :
    K.mul (K.add K.one x) a' = K.add (K.mul (K.add K.one (K.neg x)) a) hf := by
  have t : K.mul (K.add K.one x) a' = K.add (K.add (K.mul (K.add K.one (K.neg x)) a) hf)
      (K.add (K.add a' (K.neg a)) (K.neg (K.add (K.neg (K.mul x (K.add a' a))) hf))) := by lib_ring
  exact t.trans (by rw [st]; lib_ring)

theorem forced_damp (a a' x hf : R) (hx : P.nn x) (st : K.add a' (K.neg a) = K.add (K.neg (K.mul x (K.add a' a))) hf) :
    Le K P (K.mul (K.mul (K.add K.one x) (K.add K.one x)) (K.mul a' a'))
      (K.add (two K (K.mul (K.mul (K.add K.one x) (K.add K.one x)) (K.mul a a))) (two K (K.mul hf hf))) := by
  have e := forced_form K a a' x hf st
  have l := sq_add_le K P (K.mul (K.add K.one (K.neg x)) a) hf
  have e2 : K.mul (K.mul (K.add K.one x) (K.add K.one x)) (K.mul a' a')
      = K.mul (K.add (K.mul (K.add K.one (K.neg x)) a) hf) (K.add (K.mul (K.add K.one (K.neg x)) a) hf) := by
    rw [← e]; lib_ring
  rw [e2]
  apply le_trans' K P _ _ _ l
  apply le_add' K P _ _ _ _ _ (le_refl' K P _)
  -- (1 − x)² a² ≤ (1 + x)² a²: difference 4x a² ≥ 0
  unfold two
  refine ⟨K.add (K.mul (K.add (K.add x x) (K.add x x)) (K.mul a a)) (K.mul (K.add (K.add x x) (K.add x x)) (K.mul a a)),
    P.nn_add _ _ (P.nn_mul _ _ (P.nn_add _ _ (P.nn_add _ _ hx hx) (P.nn_add _ _ hx hx)) (P.nn_sq a))
      (P.nn_mul _ _ (P.nn_add _ _ (P.nn_add _ _ hx hx) (P.nn_add _ _ hx hx)) (P.nn_sq a)), ?_⟩
  lib_ring

end Gen

end ForcedDamp

#print axioms ForcedDamp.forced_form
#print axioms ForcedDamp.forced_damp
