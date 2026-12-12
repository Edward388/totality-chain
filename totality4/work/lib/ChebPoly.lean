/-
  lib/ChebPoly.lean — T46 shared library: Chebyshev polynomials of the first kind as coefficient lists,
  over any commutative ring, and their product formula, coefficientwise:
    chT 0 = [1], chT 1 = [0, 1], chT (n+2) = 2x chT (n+1) - chT n
    cf_T2_zero, cf_T2_succ   the recurrence read on coefficients
    prod_formula             2 T_a T_(a+d) = T_(a+a+d) + T_d          (every coefficient)
    demo_t3                  T_3 = 4x^3 - 3x over Int
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CompBridge
import lib.ResMulFirstAll

namespace LibChebPoly
open DetChain LibRing LibPoly LibSylvRes LibSylvScal LibCfMul LibCfRing LibResCoprime LibPolyComp LibCompLaws
  LibCompBridge

variable {R : Type} (K : CRing R)

/-- The constant 2. -/
def two : R := K.add K.one K.one

/-- Chebyshev polynomial of the first kind, T_n(cos t) = cos(n t). -/
def chT : Nat → List R
  | 0 => [K.one]
  | 1 => [K.zero, K.one]
  | n + 2 => addP K (K.zero :: mulC K (two K) (chT (n + 1))) (mulC K (K.neg K.one) (chT n))

theorem cf_T2_zero (n : Nat) : cf K (chT K (n + 2)) 0 = K.neg (cf K (chT K n) 0) := by
  show cf K (addP K (K.zero :: mulC K (two K) (chT K (n + 1))) (mulC K (K.neg K.one) (chT K n))) 0 = _
  rw [cf_addP, cf_mulC]; show K.add K.zero _ = _; lib_ring

theorem cf_T2_succ (n j : Nat) :
    cf K (chT K (n + 2)) (j + 1) = K.add (K.mul (two K) (cf K (chT K (n + 1)) j)) (K.neg (cf K (chT K n) (j + 1))) := by
  show cf K (addP K (K.zero :: mulC K (two K) (chT K (n + 1))) (mulC K (K.neg K.one) (chT K n))) (j + 1) = _
  rw [cf_addP, cf_mulC]; show K.add (cf K (mulC K (two K) (chT K (n + 1))) j) _ = _
  rw [cf_mulC]; lib_ring

/-- Product with the factor `2x`, read on coefficients. -/
theorem cf_mul_x0 (Z : List R) : cf K (mulP K [K.zero, K.one] Z) 0 = K.zero := by
  rw [cf_mulP_lin]; show K.add (K.mul K.zero _) K.zero = _; lib_ring

theorem cf_mul_xs (Z : List R) (j : Nat) : cf K (mulP K [K.zero, K.one] Z) (j + 1) = cf K Z j := by
  rw [cf_mulP_lin]; show K.add (K.mul K.zero _) (cf K (mulC K K.one Z) j) = _
  rw [cf_mulC]; lib_ring

/-- `T_(n+2) ≡ x · 2 T_(n+1) − T_n` as a product: coefficient of `T_(n+2) Z`. -/
theorem cf_T2_mul (n : Nat) (Z : List R) (j : Nat) :
    cf K (mulP K (chT K (n + 2)) Z) j
      = K.add (K.mul (two K) (cf K (mulP K [K.zero, K.one] (mulP K (chT K (n + 1)) Z)) j))
          (K.neg (cf K (mulP K (chT K n) Z) j)) := by
  show cf K (mulP K (addP K (K.zero :: mulC K (two K) (chT K (n + 1))) (mulC K (K.neg K.one) (chT K n))) Z) j = _
  rw [cf_mulP_addP_l, cf_mulP_mulC]
  have h : cf K (mulP K (K.zero :: mulC K (two K) (chT K (n + 1))) Z) j
      = K.mul (two K) (cf K (mulP K [K.zero, K.one] (mulP K (chT K (n + 1)) Z)) j) := by
    show cf K (addP K (mulC K K.zero Z) (K.zero :: mulP K (mulC K (two K) (chT K (n + 1))) Z)) j = _
    rw [cf_addP, cf_mulC]
    cases j with
    | zero => rw [cf_mul_x0]; show K.add (K.mul K.zero _) K.zero = _; lib_ring
    | succ j =>
      rw [cf_mul_xs]
      show K.add (K.mul K.zero _) (cf K (mulP K (mulC K (two K) (chT K (n + 1))) Z) j) = _
      rw [cf_mulP_mulC]; lib_ring
  rw [h]; lib_ring

def PF (a d : Nat) : Prop :=
  ∀ j, K.mul (two K) (cf K (mulP K (chT K a) (chT K (a + d))) j) = K.add (cf K (chT K (a + a + d)) j) (cf K (chT K d) j)

theorem pf0 (d : Nat) : PF K 0 d := fun j => by
  show K.mul (two K) (cf K (mulP K [K.one] (chT K (0 + d))) j) = K.add (cf K (chT K (0 + 0 + d)) j) _
  rw [LibResMulFirstAll.cf_one_mul, show 0 + d = d by lib_nat]
  unfold two; lib_ring

theorem pf1 (d : Nat) : PF K 1 d := fun j => by
  show K.mul (two K) (cf K (mulP K [K.zero, K.one] (chT K (1 + d))) j) = K.add (cf K (chT K (1 + 1 + d)) j) _
  rw [show 1 + d = d + 1 by lib_nat, show 1 + 1 + d = d + 2 by lib_nat]
  cases j with
  | zero => rw [cf_mul_x0, cf_T2_zero]; lib_ring
  | succ j => rw [cf_mul_xs, cf_T2_succ]; lib_ring

theorem pf_step (a d : Nat) (h0 : PF K a (d + 2)) (h1 : PF K (a + 1) (d + 1)) : PF K (a + 2) d := fun j => by
  show K.mul (two K) (cf K (mulP K (chT K (a + 2)) (chT K (a + 2 + d))) j) = K.add (cf K (chT K (a + 2 + (a + 2) + d)) j) _
  rw [show a + 2 + d = a + 1 + (d + 1) by lib_nat, show a + 2 + (a + 2) + d = a + a + (d + 2) + 2 by lib_nat, cf_T2_mul]
  have g0 := h0
  have g1 := h1
  unfold PF at g0 g1
  rw [show a + (d + 2) = a + 1 + (d + 1) by lib_nat] at g0
  rw [show a + 1 + (a + 1) + (d + 1) = a + a + (d + 2) + 1 by lib_nat] at g1
  cases j with
  | zero =>
    rw [cf_mul_x0, cf_T2_zero]
    have e : K.mul (two K) (K.add (K.mul (two K) K.zero) (K.neg (cf K (mulP K (chT K a) (chT K (a + 1 + (d + 1)))) 0)))
        = K.neg (K.mul (two K) (cf K (mulP K (chT K a) (chT K (a + 1 + (d + 1)))) 0)) := by lib_ring
    rw [e, g0 0, cf_T2_zero K d]; lib_ring
  | succ j =>
    rw [cf_mul_xs, cf_T2_succ]
    have e : K.mul (two K) (K.add (K.mul (two K) (cf K (mulP K (chT K (a + 1)) (chT K (a + 1 + (d + 1)))) j))
          (K.neg (cf K (mulP K (chT K a) (chT K (a + 1 + (d + 1)))) (j + 1))))
        = K.add (K.mul (two K) (K.mul (two K) (cf K (mulP K (chT K (a + 1)) (chT K (a + 1 + (d + 1)))) j)))
          (K.neg (K.mul (two K) (cf K (mulP K (chT K a) (chT K (a + 1 + (d + 1)))) (j + 1)))) := by lib_ring
    rw [e, g1 j, g0 (j + 1), cf_T2_succ K d j]; lib_ring

theorem pf_pair : ∀ a : Nat, And (∀ d, PF K a d) (∀ d, PF K (a + 1) d)
  | 0 => ⟨pf0 K, pf1 K⟩
  | a + 1 => ⟨(pf_pair a).2, fun d => pf_step K a d ((pf_pair a).1 (d + 2)) ((pf_pair a).2 (d + 1))⟩

/-- **Product formula.** `2 T_a T_(a+d) ≡ T_(a+a+d) + T_d`, coefficientwise. -/
theorem prod_formula (a d : Nat) : CEq K (mulC K (two K) (mulP K (chT K a) (chT K (a + d)))) (addP K (chT K (a + a + d)) (chT K d)) :=
  fun j => by rw [cf_mulC, cf_addP]; exact (pf_pair K a).1 d j

theorem demo_t3 : chT LibInt.intR 3 = [0, -3, 0, 4] := by decide

end LibChebPoly

#print axioms LibChebPoly.cf_T2_zero
#print axioms LibChebPoly.cf_T2_succ
#print axioms LibChebPoly.cf_mul_x0
#print axioms LibChebPoly.cf_mul_xs
#print axioms LibChebPoly.cf_T2_mul
#print axioms LibChebPoly.pf0
#print axioms LibChebPoly.pf1
#print axioms LibChebPoly.pf_step
#print axioms LibChebPoly.pf_pair
#print axioms LibChebPoly.prod_formula
#print axioms LibChebPoly.demo_t3
