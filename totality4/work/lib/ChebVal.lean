/-
  lib/ChebVal.lean — T46 shared library: values of Chebyshev polynomials, over any commutative ring:
    T_comp_ev      T_m(T_n(x)) = T_(mn)(x)
    U_comp_ev      U_m(T_(n+1)(x)) U_n(x) = U_(m(n+1)+n)(x)
    T_zero, U_zero T_(2k)(0) = U_(2k)(0) = (-1)^k,  T_(2k+1)(0) = U_(2k+1)(0) = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ChebUComp
import lib.ChebParity
import lib.ResCoprimeDemo

namespace LibChebVal
open DetChain LibRing LibPoly LibSylvRes LibResCoprime LibPolyComp LibChebPoly LibChebU LibChebComp LibChebUComp LibChebParity

variable {R : Type} (K : CRing R)

/-- **T_m(T_n(x)) = T_(mn)(x).** -/
theorem T_comp_ev (m n : Nat) (x : R) : ev K (chT K m) (ev K (chT K n) x) = ev K (chT K (m * n)) x := by
  rw [← ev_comp]; exact LibResCoprimeDemo.ev_ceq K _ _ (cheb_comp K m n) x

/-- **U_m(T_(n+1)(x)) U_n(x) = U_(m(n+1)+n)(x).** -/
theorem U_comp_ev (m n : Nat) (x : R) :
    K.mul (ev K (chU K m) (ev K (chT K (n + 1)) x)) (ev K (chU K n) x) = ev K (chU K (m * (n + 1) + n)) x := by
  rw [← ev_comp, ← ev_mulP]; exact LibResCoprimeDemo.ev_ceq K _ _ (u_comp K m n) x

theorem T_zero : ∀ k : Nat,
    And (ev K (chT K (2 * k)) K.zero = pw K (K.neg K.one) k) (ev K (chT K (2 * k + 1)) K.zero = K.zero)
  | 0 => ⟨by show K.add K.one (K.mul K.zero K.zero) = K.one; lib_ring,
          by show K.add K.zero (K.mul K.zero (K.add K.one (K.mul K.zero K.zero))) = K.zero; lib_ring⟩
  | k + 1 => by
    have ih := T_zero k
    refine ⟨?_, ?_⟩
    · rw [show 2 * (k + 1) = 2 * k + 2 by lib_nat, ev_T2, ih.1]
      show _ = K.mul (pw K (K.neg K.one) k) (K.neg K.one); lib_ring
    · rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by lib_nat, ev_T2, ih.2]; lib_ring

theorem U_zero : ∀ k : Nat,
    And (ev K (chU K (2 * k)) K.zero = pw K (K.neg K.one) k) (ev K (chU K (2 * k + 1)) K.zero = K.zero)
  | 0 => ⟨by show K.add K.one (K.mul K.zero K.zero) = K.one; lib_ring,
          by show K.add K.zero (K.mul K.zero (K.add (two K) (K.mul K.zero K.zero))) = K.zero; lib_ring⟩
  | k + 1 => by
    have ih := U_zero k
    refine ⟨?_, ?_⟩
    · rw [show 2 * (k + 1) = 2 * k + 2 by lib_nat, ev_U2, ih.1]
      show _ = K.mul (pw K (K.neg K.one) k) (K.neg K.one); lib_ring
    · rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by lib_nat, ev_U2, ih.2]; lib_ring

end LibChebVal

#print axioms LibChebVal.T_comp_ev
#print axioms LibChebVal.U_comp_ev
#print axioms LibChebVal.T_zero
#print axioms LibChebVal.U_zero
