/-
  lib/ChebNegOne.lean — T46 shared library: values of the Chebyshev polynomials at -1, over any commutative
  ring:
    ev_T_negone    T_n(-1) = (-1)^n
    ev_U_negone    U_n(-1) = (-1)^n (n + 1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ChebPell

namespace LibChebNegOne
open DetChain LibRing LibPoly LibSylvRes LibChebPoly LibChebU LibChebParity

variable {R : Type} (K : CRing R)

theorem t_pair : ∀ n : Nat,
    And (ev K (chT K n) (K.neg K.one) = pw K (K.neg K.one) n) (ev K (chT K (n + 1)) (K.neg K.one) = pw K (K.neg K.one) (n + 1))
  | 0 => ⟨by show K.add K.one (K.mul (K.neg K.one) K.zero) = K.one; lib_ring,
          by show K.add K.zero (K.mul (K.neg K.one) (K.add K.one (K.mul (K.neg K.one) K.zero))) = K.mul K.one (K.neg K.one)
             lib_ring⟩
  | n + 1 => ⟨(t_pair n).2, by
      rw [ev_T2, (t_pair n).2, (t_pair n).1]
      show _ = K.mul (K.mul (pw K (K.neg K.one) n) (K.neg K.one)) (K.neg K.one)
      show K.add (K.mul (K.neg K.one) (K.mul (two K) (K.mul (pw K (K.neg K.one) n) (K.neg K.one)))) (K.neg (pw K (K.neg K.one) n)) = _
      unfold two; lib_ring⟩

/-- **T_n(−1) = (−1)^n.** -/
theorem ev_T_negone (n : Nat) : ev K (chT K n) (K.neg K.one) = pw K (K.neg K.one) n := (t_pair K n).1

theorem u_pair : ∀ n : Nat,
    And (ev K (chU K n) (K.neg K.one) = K.mul (pw K (K.neg K.one) n) (castN K (n + 1)))
      (ev K (chU K (n + 1)) (K.neg K.one) = K.mul (pw K (K.neg K.one) (n + 1)) (castN K (n + 2)))
  | 0 => ⟨by show K.add K.one (K.mul (K.neg K.one) K.zero) = K.mul K.one (K.add K.one K.zero); lib_ring,
          by show K.add K.zero (K.mul (K.neg K.one) (K.add (two K) (K.mul (K.neg K.one) K.zero)))
               = K.mul (K.mul K.one (K.neg K.one)) (K.add K.one (K.add K.one K.zero))
             unfold two; lib_ring⟩
  | n + 1 => ⟨(u_pair n).2, by
      rw [ev_U2, (u_pair n).2, (u_pair n).1]
      show K.add (K.mul (K.neg K.one) (K.mul (two K) (K.mul (K.mul (pw K (K.neg K.one) n) (K.neg K.one))
          (K.add K.one (castN K (n + 1)))))) (K.neg (K.mul (pw K (K.neg K.one) n) (castN K (n + 1))))
        = K.mul (K.mul (K.mul (pw K (K.neg K.one) n) (K.neg K.one)) (K.neg K.one)) (K.add K.one (K.add K.one (castN K (n + 1))))
      unfold two; lib_ring⟩

/-- **U_n(−1) = (−1)^n (n + 1).** -/
theorem ev_U_negone (n : Nat) : ev K (chU K n) (K.neg K.one) = K.mul (pw K (K.neg K.one) n) (castN K (n + 1)) := (u_pair K n).1

theorem demo_no : ev LibInt.intR (chU LibInt.intR 5) (-1) = -6 ∧ ev LibInt.intR (chT LibInt.intR 5) (-1) = -1 := by decide

end LibChebNegOne

#print axioms LibChebNegOne.t_pair
#print axioms LibChebNegOne.ev_T_negone
#print axioms LibChebNegOne.u_pair
#print axioms LibChebNegOne.ev_U_negone
#print axioms LibChebNegOne.demo_no
