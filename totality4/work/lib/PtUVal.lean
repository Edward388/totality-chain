/-
  lib/PtUVal.lean — T46 shared library: values of the Chebyshev polynomials of lib/PtCheb at ±1 (for the
  SU(2) characters U_n: the dimension n + 1 of the representation V_n):
    evP_twoT             2 evaluates to 1 + 1
    u_at_one             U_n(1) = n + 1
    t_at_one             T_n(1) = 1
    u_at_neg_one         U_n(−1) = (−1)^n (n + 1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtTU

namespace LibPtUVal
open DetChain LibRing LibPoly LibSylvRes LibResCoprime LibPolyNorm LibPolyCRing LibPolyEv LibPtCheb LibPtCG

variable {R : Type} [DecidableEq R] (K : CRing R)

theorem evP_twoT (x : R) : evP K x (twoT K) = K.add K.one K.one := by
  show evP K x ((polyR K).add (polyR K).one (polyR K).one) = _
  rw [evP_add, evP_one]

theorem u_one_pair : ∀ n : Nat, evP K K.one (Ut K n) = castN K (n + 1) ∧ evP K K.one (Ut K (n + 1)) = castN K (n + 2)
  | 0 => by
    refine ⟨?_, ?_⟩
    · show evP K K.one (polyR K).one = K.add K.one K.zero
      rw [evP_one]; lib_ring
    · rw [Ut_one, evP_mul, evP_X, evP_twoT]
      show _ = K.add K.one (K.add K.one K.zero); lib_ring
  | n + 1 => by
    have ih := u_one_pair n
    refine ⟨ih.2, ?_⟩
    rw [Ut_rec, evP_add, evP_neg, evP_mul, evP_mul, evP_X, evP_twoT, ih.1, ih.2]
    show _ = K.add K.one (K.add K.one (castN K (n + 1)))
    show K.add (K.mul K.one (K.mul (K.add K.one K.one) (K.add K.one (castN K (n + 1))))) (K.neg (castN K (n + 1))) = _
    lib_ring

/-- **U_n(1) = n + 1.** -/
theorem u_at_one (n : Nat) : evP K K.one (Ut K n) = castN K (n + 1) := (u_one_pair K n).1

theorem t_one_pair : ∀ n : Nat, evP K K.one (Tt K n) = K.one ∧ evP K K.one (Tt K (n + 1)) = K.one
  | 0 => ⟨evP_one K K.one, evP_X K K.one⟩
  | n + 1 => by
    have ih := t_one_pair n
    refine ⟨ih.2, ?_⟩
    rw [Tt_rec, evP_add, evP_neg, evP_mul, evP_mul, evP_X, evP_twoT, ih.1, ih.2]; lib_ring

/-- **T_n(1) = 1.** -/
theorem t_at_one (n : Nat) : evP K K.one (Tt K n) = K.one := (t_one_pair K n).1

theorem u_neg_pair : ∀ n : Nat,
    evP K (K.neg K.one) (Ut K n) = K.mul (pw K (K.neg K.one) n) (castN K (n + 1)) ∧
    evP K (K.neg K.one) (Ut K (n + 1)) = K.mul (pw K (K.neg K.one) (n + 1)) (castN K (n + 2))
  | 0 => by
    refine ⟨?_, ?_⟩
    · show evP K _ (polyR K).one = K.mul K.one (K.add K.one K.zero)
      rw [evP_one]; lib_ring
    · rw [Ut_one, evP_mul, evP_X, evP_twoT]
      show _ = K.mul (K.mul K.one (K.neg K.one)) (K.add K.one (K.add K.one K.zero)); lib_ring
  | n + 1 => by
    have ih := u_neg_pair n
    refine ⟨ih.2, ?_⟩
    rw [Ut_rec, evP_add, evP_neg, evP_mul, evP_mul, evP_X, evP_twoT, ih.1, ih.2]
    show _ = K.mul (K.mul (K.mul (pw K (K.neg K.one) n) (K.neg K.one)) (K.neg K.one))
      (K.add K.one (K.add K.one (castN K (n + 1))))
    show K.add (K.mul (K.neg K.one) (K.mul (K.add K.one K.one)
      (K.mul (K.mul (pw K (K.neg K.one) n) (K.neg K.one)) (K.add K.one (castN K (n + 1))))))
      (K.neg (K.mul (pw K (K.neg K.one) n) (castN K (n + 1)))) = _
    lib_ring

/-- **U_n(−1) = (−1)^n (n + 1).** -/
theorem u_at_neg_one (n : Nat) : evP K (K.neg K.one) (Ut K n) = K.mul (pw K (K.neg K.one) n) (castN K (n + 1)) :=
  (u_neg_pair K n).1

end LibPtUVal

#print axioms LibPtUVal.evP_twoT
#print axioms LibPtUVal.u_one_pair
#print axioms LibPtUVal.u_at_one
#print axioms LibPtUVal.t_one_pair
#print axioms LibPtUVal.t_at_one
#print axioms LibPtUVal.u_neg_pair
#print axioms LibPtUVal.u_at_neg_one
