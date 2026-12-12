/-
  lib/ChebDim.lean — T46 shared library: the dimension count behind the Clebsch–Gordan rule of
  lib/ChebCG, over any commutative ring (value at x = 1):
    ev_usum_one    Σ_(k < N) U_(d+2k)(1) = N (d + N)
    cg_dim         (a + 1)(a + d + 1) = Σ_(k ≤ a) (d + 2k + 1)   as the value of U_a U_(a+d) ≡ Σ U_(d+2k) at 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ChebCG
import lib.ResCoprimeDemo

namespace LibChebDim
open DetChain LibRing LibPoly LibSylvRes LibCfMul LibResCoprime LibChebPoly LibChebU LibChebCG

variable {R : Type} (K : CRing R)

theorem ev_usum_one : ∀ (N d : Nat), ev K (usum K d N) K.one = K.mul (castN K N) (castN K (d + N))
  | 0, d => by show K.zero = K.mul K.zero _; lib_ring
  | N + 1, d => by
    show ev K (addP K (chU K d) (usum K (d + 2) N)) K.one = _
    rw [ev_addP, ev_U_one, ev_usum_one N (d + 2), show d + 2 + N = d + N + 1 + 1 by lib_nat,
      show d + (N + 1) = d + N + 1 by lib_nat]
    show K.add (K.add K.one (castN K d)) (K.mul (castN K N) (K.add K.one (K.add K.one (castN K (d + N)))))
      = K.mul (K.add K.one (castN K N)) (K.add K.one (castN K (d + N)))
    rw [LibBinom.castN_add K d N]; lib_ring

/-- **Dimension count.** The value at 1 of `U_a U_(a+d) ≡ Σ_(k ≤ a) U_(d+2k)`. -/
theorem cg_dim (a d : Nat) :
    K.mul (castN K (a + 1)) (castN K (a + d + 1)) = K.mul (castN K (a + 1)) (castN K (d + (a + 1))) := by
  have h := LibResCoprimeDemo.ev_ceq K _ _ (cg_sum K a d) K.one
  rw [ev_mulP, ev_U_one, ev_U_one, ev_usum_one] at h
  exact h

theorem demo_dim : (2 + 1) * (2 + 3 + 1) = (3 + 1) + (3 + 2 + 1) + (3 + 4 + 1) := by decide

end LibChebDim

#print axioms LibChebDim.ev_usum_one
#print axioms LibChebDim.cg_dim
#print axioms LibChebDim.demo_dim
