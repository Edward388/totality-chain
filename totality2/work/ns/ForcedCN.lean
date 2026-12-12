/-
  ns/ForcedCN.lean — T37 cycle 786 (goal G497): one mode of the linear Crank–Nicolson step with a given forcing f
  (the semi-implicit scheme: dissipation implicit, nonlinearity explicit), over an ordered field (ℚ included):
    a' − a = −x(a' + a) + h f,   x = hνk ≥ 0
  has the solution a' = ((1 − x)a + h f)·(1 + x)⁻¹ and no other. So the semi-implicit dyadic scheme always has a
  unique next state over ℚ (the implicit CN step needs roots of a quadratic system).

  Lean 4 core plus ns/StokesCN, ns/GoodModesQ (ne_of_one_add), lib/RingTac.
    forced_exist   the formula solves the step
    forced_unique  any two solutions coincide
-/
import ns.StokesCN

namespace ForcedCN
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge GoodModesQ

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)
include O

theorem forced_exist (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)
    (a x hf : R) (hx : O.nn x) :
    let a' := K.mul (K.add (K.mul (K.add K.one (K.neg x)) a) hf) (inv (K.add K.one x))
    K.add a' (K.neg a) = K.add (K.neg (K.mul x (K.add a' a))) hf := by
  intro a'
  have hi := mul_inv _ (ne_of_one_add K O h10 x hx)
  -- (1+x)a' = (1−x)a + hf, then rearrange
  have e : K.mul (K.add K.one x) a' = K.add (K.mul (K.add K.one (K.neg x)) a) hf := by
    show K.mul (K.add K.one x) (K.mul (K.add (K.mul (K.add K.one (K.neg x)) a) hf) (inv (K.add K.one x))) = _
    have : K.mul (K.add K.one x) (K.mul (K.add (K.mul (K.add K.one (K.neg x)) a) hf) (inv (K.add K.one x)))
        = K.mul (K.mul (K.add K.one x) (inv (K.add K.one x))) (K.add (K.mul (K.add K.one (K.neg x)) a) hf) := by lib_ring
    rw [this, hi]; lib_ring
  have t : K.add a' (K.neg a) = K.add (K.add (K.neg (K.mul x (K.add a' a))) hf)
      (K.add (K.mul (K.add K.one x) a') (K.neg (K.add (K.mul (K.add K.one (K.neg x)) a) hf))) := by lib_ring
  exact t.trans (by rw [e]; lib_ring)

theorem forced_unique (h10 : K.one ≠ K.zero) (a a' b' x hf : R) (hx : O.nn x)
    (s1 : K.add a' (K.neg a) = K.add (K.neg (K.mul x (K.add a' a))) hf)
    (s2 : K.add b' (K.neg a) = K.add (K.neg (K.mul x (K.add b' a))) hf) : a' = b' := by
  have d : K.mul (K.add K.one x) (K.add a' (K.neg b')) = K.zero := by
    have t : K.mul (K.add K.one x) (K.add a' (K.neg b'))
        = K.add (K.add (K.add a' (K.neg a)) (K.neg (K.add (K.neg (K.mul x (K.add a' a))) hf)))
          (K.neg (K.add (K.add b' (K.neg a)) (K.neg (K.add (K.neg (K.mul x (K.add b' a))) hf)))) := by lib_ring
    exact t.trans (by rw [s1, s2]; lib_ring)
  cases O.noZD _ _ d with
  | inl e => exact absurd e (ne_of_one_add K O h10 x hx)
  | inr e =>
    have : a' = K.add (K.add a' (K.neg b')) b' := by lib_ring
    rw [this, e]; lib_ring

end Gen

end ForcedCN

#print axioms ForcedCN.forced_exist
#print axioms ForcedCN.forced_unique
