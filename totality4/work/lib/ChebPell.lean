/-
  lib/ChebPell.lean — T46 shared library: the Pell identity for Chebyshev polynomials, at every point of
  any commutative ring, and the Pell-solution generator it gives:
    ev_TU          T_(n+1)(x) = U_(n+1)(x) - x U_n(x)
    ev_U_succ      U_(n+1)(x) = x U_n(x) + T_(n+1)(x)
    ev_T_succ2     T_(n+2)(x) = x T_(n+1)(x) + (x^2 - 1) U_n(x)
    cheb_pell      T_(n+1)(x)^2 - (x^2 - 1) U_n(x)^2 = 1
    pell_gen       a^2 - D b^2 = 1  ⇒  T_(n+1)(a)^2 - D (b U_n(a))^2 = 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ChebU
import lib.ResCoprimeDemo

namespace LibChebPell
open DetChain LibRing LibPoly LibSylvRes LibSylvScal LibCfMul LibCfRing LibResCoprime LibChebPoly LibChebRec LibChebU
  LibChebParity

variable {R : Type} (K : CRing R)

theorem ev_TU (n : Nat) (x : R) :
    ev K (chT K (n + 1)) x = K.add (ev K (chU K (n + 1)) x) (K.neg (K.mul x (ev K (chU K n) x))) := by
  rw [LibResCoprimeDemo.ev_ceq K _ _ (T_eq_U K n) x]
  show ev K (addP K (chU K (n + 1)) (mulC K (K.neg K.one) (K.zero :: chU K n))) x = _
  rw [ev_addP, ev_mulC, ev_cons]; lib_ring

theorem ev_U_succ (n : Nat) (x : R) :
    ev K (chU K (n + 1)) x = K.add (K.mul x (ev K (chU K n) x)) (ev K (chT K (n + 1)) x) := by
  rw [ev_TU]; lib_ring

theorem ev_T_succ2 (n : Nat) (x : R) :
    ev K (chT K (n + 2)) x
      = K.add (K.mul x (ev K (chT K (n + 1)) x)) (K.mul (K.add (K.mul x x) (K.neg K.one)) (ev K (chU K n) x)) := by
  rw [ev_TU K (n + 1), ev_TU K n, ev_U2]; unfold two; lib_ring

/-- **Pell identity.** -/
theorem cheb_pell (x : R) : ∀ n : Nat,
    K.add (K.mul (ev K (chT K (n + 1)) x) (ev K (chT K (n + 1)) x))
      (K.neg (K.mul (K.add (K.mul x x) (K.neg K.one)) (K.mul (ev K (chU K n) x) (ev K (chU K n) x)))) = K.one
  | 0 => by
    show K.add (K.mul (K.add K.zero (K.mul x (K.add K.one (K.mul x K.zero))))
        (K.add K.zero (K.mul x (K.add K.one (K.mul x K.zero)))))
      (K.neg (K.mul (K.add (K.mul x x) (K.neg K.one))
        (K.mul (K.add K.one (K.mul x K.zero)) (K.add K.one (K.mul x K.zero))))) = K.one
    lib_ring
  | n + 1 => by
    have ih := cheb_pell x n
    rw [ev_T_succ2, ev_U_succ]
    refine Eq.trans ?_ ih; lib_ring

/-- **Pell-solution generator.** -/
theorem pell_gen (a b D : R) (h : K.add (K.mul a a) (K.neg (K.mul D (K.mul b b))) = K.one) (n : Nat) :
    K.add (K.mul (ev K (chT K (n + 1)) a) (ev K (chT K (n + 1)) a))
      (K.neg (K.mul D (K.mul (K.mul b (ev K (chU K n) a)) (K.mul b (ev K (chU K n) a))))) = K.one := by
  have hD : K.add (K.mul a a) (K.neg K.one) = K.mul D (K.mul b b) := by
    rw [← h]; lib_ring
  have e := cheb_pell K a n
  rw [hD] at e
  refine Eq.trans ?_ e; lib_ring

/-- Example: from 3^2 - 2·2^2 = 1, the next solution T_2(3) = 17, 2·U_1(3) = 12. -/
theorem demo_pell : ev LibInt.intR (chT LibInt.intR 2) 3 = 17 ∧ 2 * ev LibInt.intR (chU LibInt.intR 1) 3 = 12 := by decide

end LibChebPell

#print axioms LibChebPell.ev_TU
#print axioms LibChebPell.ev_U_succ
#print axioms LibChebPell.ev_T_succ2
#print axioms LibChebPell.cheb_pell
#print axioms LibChebPell.pell_gen
#print axioms LibChebPell.demo_pell
