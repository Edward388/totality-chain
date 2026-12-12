/-
  lib/ChebLucas.lean — T46 shared library: Chebyshev polynomials evaluated at x are Lucas sequences with
  P = 2x, Q = 1 (lib/LucasSeq), over any commutative ring:
    U_lucas    U_n(x) = U_(n+1)(2x, 1)
    T_lucas    2 T_n(x) = V_n(2x, 1)
    T_dbl      2 T_n(x)^2 = T_(2n)(x) + 1   (values, from lib/ChebPoly.prod_formula)
    T_dbl_cf   2 T_n^2 ≡ T_(2n) + 1          (coefficientwise)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ChebPell
import lib.LucasSeq

namespace LibChebLucas
open DetChain LibRing LibPoly LibSylvRes LibResCoprime LibChebPoly LibChebU LibChebParity LibChebPell

variable {R : Type} (K : CRing R)

/-- **U_n(x) is the Lucas sequence U_(n+1)(2x, 1).** -/
theorem U_lucas (x : R) (n : Nat) :
    ev K (chU K n) x = LibLucasSeq.U K (K.mul (two K) x) K.one (n + 1) :=
  LibLucasSeq.uniq K (K.mul (two K) x) K.one (fun n => ev K (chU K n) x)
    (fun n => LibLucasSeq.U K (K.mul (two K) x) K.one (n + 1))
    (fun n => by
      show ev K (chU K (n + 2)) x
        = K.add (K.mul (K.mul (two K) x) (ev K (chU K (n + 1)) x)) (K.neg (K.mul K.one (ev K (chU K n) x)))
      rw [LibChebU.ev_U2]; lib_ring)
    (fun n => by
      show LibLucasSeq.U K _ _ (n + 1 + 2) = _
      rw [LibLucasSeq.rec_U K _ _ (n + 1)])
    (by show K.add K.one (K.mul x K.zero) = K.one; lib_ring)
    (by show K.add K.zero (K.mul x (K.add (two K) (K.mul x K.zero)))
          = K.add (K.mul (K.mul (two K) x) K.one) (K.neg (K.mul K.one K.zero))
        lib_ring) n

/-- **2 T_n(x) is the Lucas sequence V_n(2x, 1).** -/
theorem T_lucas (x : R) (n : Nat) :
    K.mul (two K) (ev K (chT K n) x) = LibLucasSeq.V K (K.mul (two K) x) K.one n :=
  LibLucasSeq.uniq K (K.mul (two K) x) K.one (fun n => K.mul (two K) (ev K (chT K n) x))
    (LibLucasSeq.V K (K.mul (two K) x) K.one)
    (fun n => by
      show K.mul (two K) (ev K (chT K (n + 2)) x)
        = K.add (K.mul (K.mul (two K) x) (K.mul (two K) (ev K (chT K (n + 1)) x))) (K.neg (K.mul K.one (K.mul (two K) (ev K (chT K n) x))))
      rw [LibChebParity.ev_T2]; lib_ring)
    (LibLucasSeq.rec_V K _ _)
    (by show K.mul (two K) (K.add K.one (K.mul x K.zero)) = K.add K.one K.one; unfold two; lib_ring)
    (by show K.mul (two K) (K.add K.zero (K.mul x (K.add K.one (K.mul x K.zero)))) = K.mul (two K) x; lib_ring) n

/-- **2 T_n^2 ≡ T_(2n) + 1**, coefficientwise. -/
theorem T_dbl_cf (n : Nat) : CEq K (mulC K (two K) (mulP K (chT K n) (chT K n))) (addP K (chT K (n + n)) [K.one]) :=
  prod_formula K n 0

/-- **2 T_n(x)^2 = T_(2n)(x) + 1.** -/
theorem T_dbl (x : R) (n : Nat) :
    K.mul (two K) (K.mul (ev K (chT K n) x) (ev K (chT K n) x)) = K.add (ev K (chT K (n + n)) x) K.one := by
  have h := LibResCoprimeDemo.ev_ceq K _ _ (T_dbl_cf K n) x
  rw [ev_mulC, ev_mulP, ev_addP] at h
  rw [h]; show K.add _ (K.add K.one (K.mul x K.zero)) = _; lib_ring

end LibChebLucas

#print axioms LibChebLucas.U_lucas
#print axioms LibChebLucas.T_lucas
#print axioms LibChebLucas.T_dbl_cf
#print axioms LibChebLucas.T_dbl
