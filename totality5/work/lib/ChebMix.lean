/-
  lib/ChebMix.lean — T46 shared library: the mixed product formula for Chebyshev polynomials of the first
  and second kind, coefficientwise, over any commutative ring:
    mix_formula    2 T_a U_(a+d) ≡ U_(a+a+d) + U_d
    demo_mix       2 T_2 U_3 = U_5 + U_1 over Int (coefficients 0..8)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ChebU

namespace LibChebMix
open DetChain LibRing LibPoly LibSylvRes LibSylvScal LibCfMul LibCfRing LibResCoprime LibChebPoly LibChebU

variable {R : Type} (K : CRing R)

def MF (a d : Nat) : Prop :=
  ∀ j, K.mul (two K) (cf K (mulP K (chT K a) (chU K (a + d))) j) = K.add (cf K (chU K (a + a + d)) j) (cf K (chU K d) j)

theorem mf0 (d : Nat) : MF K 0 d := fun j => by
  show K.mul (two K) (cf K (mulP K [K.one] (chU K (0 + d))) j) = K.add (cf K (chU K (0 + 0 + d)) j) _
  rw [LibResMulFirstAll.cf_one_mul, show 0 + d = d by lib_nat]
  unfold two; lib_ring

theorem mf1 (d : Nat) : MF K 1 d := fun j => by
  show K.mul (two K) (cf K (mulP K [K.zero, K.one] (chU K (1 + d))) j) = K.add (cf K (chU K (1 + 1 + d)) j) _
  rw [show 1 + d = d + 1 by lib_nat, show 1 + 1 + d = d + 2 by lib_nat]
  cases j with
  | zero => rw [cf_mul_x0, cf_U2_zero]; lib_ring
  | succ j => rw [cf_mul_xs, cf_U2_succ]; lib_ring

theorem mf_step (a d : Nat) (h0 : MF K a (d + 2)) (h1 : MF K (a + 1) (d + 1)) : MF K (a + 2) d := fun j => by
  show K.mul (two K) (cf K (mulP K (chT K (a + 2)) (chU K (a + 2 + d))) j) = K.add (cf K (chU K (a + 2 + (a + 2) + d)) j) _
  rw [show a + 2 + d = a + 1 + (d + 1) by lib_nat, show a + 2 + (a + 2) + d = a + a + (d + 2) + 2 by lib_nat, cf_T2_mul]
  have g0 := h0
  have g1 := h1
  unfold MF at g0 g1
  rw [show a + (d + 2) = a + 1 + (d + 1) by lib_nat] at g0
  rw [show a + 1 + (a + 1) + (d + 1) = a + a + (d + 2) + 1 by lib_nat] at g1
  cases j with
  | zero =>
    rw [cf_mul_x0, cf_U2_zero]
    have e : K.mul (two K) (K.add (K.mul (two K) K.zero) (K.neg (cf K (mulP K (chT K a) (chU K (a + 1 + (d + 1)))) 0)))
        = K.neg (K.mul (two K) (cf K (mulP K (chT K a) (chU K (a + 1 + (d + 1)))) 0)) := by lib_ring
    rw [e, g0 0, cf_U2_zero K d]; lib_ring
  | succ j =>
    rw [cf_mul_xs, cf_U2_succ]
    have e : K.mul (two K) (K.add (K.mul (two K) (cf K (mulP K (chT K (a + 1)) (chU K (a + 1 + (d + 1)))) j))
          (K.neg (cf K (mulP K (chT K a) (chU K (a + 1 + (d + 1)))) (j + 1))))
        = K.add (K.mul (two K) (K.mul (two K) (cf K (mulP K (chT K (a + 1)) (chU K (a + 1 + (d + 1)))) j)))
          (K.neg (K.mul (two K) (cf K (mulP K (chT K a) (chU K (a + 1 + (d + 1)))) (j + 1)))) := by lib_ring
    rw [e, g1 j, g0 (j + 1), cf_U2_succ K d j]; lib_ring

theorem mf_pair : ∀ a : Nat, And (∀ d, MF K a d) (∀ d, MF K (a + 1) d)
  | 0 => ⟨mf0 K, mf1 K⟩
  | a + 1 => ⟨(mf_pair a).2, fun d => mf_step K a d ((mf_pair a).1 (d + 2)) ((mf_pair a).2 (d + 1))⟩

/-- **Mixed product formula.** `2 T_a U_(a+d) ≡ U_(a+a+d) + U_d`. -/
theorem mix_formula (a d : Nat) : CEq K (mulC K (two K) (mulP K (chT K a) (chU K (a + d)))) (addP K (chU K (a + a + d)) (chU K d)) :=
  fun j => by rw [cf_mulC, cf_addP]; exact (mf_pair K a).1 d j

theorem demo_mix : (List.range 9).map (cf LibInt.intR (LibPoly.mulC LibInt.intR 2 (mulP LibInt.intR (chT LibInt.intR 2) (chU LibInt.intR 3))))
    = (List.range 9).map (cf LibInt.intR (addP LibInt.intR (chU LibInt.intR 5) (chU LibInt.intR 1))) := by decide

end LibChebMix

#print axioms LibChebMix.mf0
#print axioms LibChebMix.mf1
#print axioms LibChebMix.mf_step
#print axioms LibChebMix.mf_pair
#print axioms LibChebMix.mix_formula
#print axioms LibChebMix.demo_mix
