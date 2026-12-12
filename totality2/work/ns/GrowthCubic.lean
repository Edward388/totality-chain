/-
  ns/GrowthCubic.lean — T37 (goal G859c2-s6g): the cubic enstrophy step Z_{t+1} ≤ Z_t + c·h·Z_t³ in growth form,
  a_t = c·h·Z_t² (the discrete h‖ω‖²-type rate), so GrowthBudget applies with that a_t. Over an ordered ring.
    cubic_growth   Z_{t+1} ≤ Z_t + chZ_t³  ⇒  Z_{t+1} ≤ (1 + chZ_t²)·Z_t,  and chZ_t² ≥ 0
  Lean 4 core plus ns/GrowthBudget.
-/
import ns.GrowthBudget

namespace GrowthCubic
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge CondEnstP

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem cubic_growth (c h : R) (Z : Nat → R) (t : Nat)
    (hs : Le K O.toCone (Z (t + 1)) (K.add (Z t) (K.mul (K.mul c h) (K.mul (Z t) (K.mul (Z t) (Z t)))))) :
    Le K O.toCone (Z (t + 1)) (K.mul (K.add K.one (K.mul (K.mul c h) (K.mul (Z t) (Z t)))) (Z t)) :=
  le_trans' K O.toCone _ _ _ hs ⟨K.zero, O.nn_zero, by
    show K.add (K.add (Z t) _) K.zero = _
    generalize Z t = z
    lib_ring⟩

theorem rate_nn (c h : R) (Z : Nat → R) (hc : O.nn c) (hh : O.nn h) (t : Nat) :
    O.nn (K.mul (K.mul c h) (K.mul (Z t) (Z t))) :=
  O.nn_mul _ _ (O.nn_mul _ _ hc hh) (O.nn_sq (Z t))

end Gen
end GrowthCubic

#print axioms GrowthCubic.cubic_growth
#print axioms GrowthCubic.rate_nn
