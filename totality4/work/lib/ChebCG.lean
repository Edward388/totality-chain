/-
  lib/ChebCG.lean — T46 shared library: the Clebsch–Gordan rule for Chebyshev polynomials of the second
  kind (characters of SU(2)), coefficientwise, over any commutative ring:
    cf_U2_mul    [x^j](U_(n+2) Z) = 2 [x^j](x U_(n+1) Z) - [x^j](U_n Z)
    cg_step      U_(a+1) U_(a+1+d) ≡ U_a U_(a+d+2) + U_d          (peeling off one irreducible)
    cg_sum       U_a U_(a+d) ≡ Σ_(k ≤ a) U_(d+2k)                  (V_a ⊗ V_(a+d) = ⊕ V_(d+2k))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ChebU

namespace LibChebCG
open DetChain LibRing LibPoly LibSylvRes LibSylvScal LibCfMul LibCfRing LibResCoprime LibChebPoly LibChebU

variable {R : Type} (K : CRing R)

theorem cf_U2_mul (n : Nat) (Z : List R) (j : Nat) :
    cf K (mulP K (chU K (n + 2)) Z) j
      = K.add (K.mul (two K) (cf K (mulP K [K.zero, K.one] (mulP K (chU K (n + 1)) Z)) j))
          (K.neg (cf K (mulP K (chU K n) Z) j)) := by
  show cf K (mulP K (addP K (K.zero :: mulC K (two K) (chU K (n + 1))) (mulC K (K.neg K.one) (chU K n))) Z) j = _
  rw [cf_mulP_addP_l, cf_mulP_mulC]
  have h : cf K (mulP K (K.zero :: mulC K (two K) (chU K (n + 1))) Z) j
      = K.mul (two K) (cf K (mulP K [K.zero, K.one] (mulP K (chU K (n + 1)) Z)) j) := by
    show cf K (addP K (mulC K K.zero Z) (K.zero :: mulP K (mulC K (two K) (chU K (n + 1))) Z)) j = _
    rw [cf_addP, cf_mulC]
    cases j with
    | zero => rw [cf_mul_x0]; show K.add (K.mul K.zero _) K.zero = _; lib_ring
    | succ j =>
      rw [cf_mul_xs]
      show K.add (K.mul K.zero _) (cf K (mulP K (mulC K (two K) (chU K (n + 1))) Z) j) = _
      rw [cf_mulP_mulC]; lib_ring
  rw [h]; lib_ring

/-- `Q a d`: `U_(a+1) U_(a+1+d) ≡ U_a U_(a+d+2) + U_d`. -/
def Q (a d : Nat) : Prop :=
  ∀ j, cf K (mulP K (chU K (a + 1)) (chU K (a + 1 + d))) j
    = K.add (cf K (mulP K (chU K a) (chU K (a + d + 2))) j) (cf K (chU K d) j)

theorem q0 (d : Nat) : Q K 0 d := fun j => by
  show cf K (mulP K [K.zero, two K] (chU K (0 + 1 + d))) j = K.add (cf K (mulP K [K.one] (chU K (0 + d + 2))) j) _
  rw [show 0 + 1 + d = d + 1 by lib_nat, show 0 + d + 2 = d + 2 by lib_nat, LibCompBridge.cf_mulP_lin,
    LibResMulFirstAll.cf_one_mul]
  cases j with
  | zero => rw [cf_U2_zero]; show K.add (K.mul K.zero _) K.zero = _; lib_ring
  | succ j =>
    rw [cf_U2_succ]; show K.add (K.mul K.zero _) (cf K (mulC K (two K) (chU K (d + 1))) j) = _
    rw [cf_mulC]; lib_ring

theorem q_step (a d : Nat) (ih : Q K a d) : Q K (a + 1) d := fun j => by
  have i1 := ih j
  rw [show a + 1 + d = a + d + 1 by lib_nat, LibResMulFirstAll.cf_mulP_comm] at i1
  show cf K (mulP K (chU K (a + 2)) (chU K (a + 1 + 1 + d))) j
    = K.add (cf K (mulP K (chU K (a + 1)) (chU K (a + 1 + d + 2))) j) (cf K (chU K d) j)
  rw [show a + 1 + 1 + d = a + d + 2 by lib_nat, show a + 1 + d + 2 = a + d + 1 + 2 by lib_nat,
    cf_U2_mul, LibResMulFirstAll.cf_mulP_comm K (chU K (a + 1)), cf_U2_mul,
    cf_mulP_congr K [K.zero, K.one] [K.zero, K.one] (mulP K (chU K (a + d + 1 + 1)) (chU K (a + 1)))
      (mulP K (chU K (a + 1)) (chU K (a + d + 2))) (fun _ => rfl)
      (fun i => LibResMulFirstAll.cf_mulP_comm K _ _ i) j,
    i1]
  lib_ring

theorem q_all (d : Nat) : ∀ a, Q K a d
  | 0 => q0 K d
  | a + 1 => q_step K a d (q_all d a)

/-- `Σ_(k < N) U_(d+2k)` as a list. -/
def usum (d : Nat) : Nat → List R
  | 0 => []
  | N + 1 => addP K (chU K d) (usum (d + 2) N)

theorem cf_usum (d : Nat) : ∀ (N : Nat) (j : Nat), cf K (usum K d (N + 1)) j = K.add (cf K (chU K d) j) (cf K (usum K (d + 2) N) j)
  | _, j => cf_addP K _ _ j

/-- **Clebsch–Gordan.** `U_a U_(a+d) ≡ Σ_(k ≤ a) U_(d+2k)`. -/
theorem cg_sum : ∀ (a d : Nat), CEq K (mulP K (chU K a) (chU K (a + d))) (usum K d (a + 1))
  | 0, d => fun j => by
    show cf K (mulP K [K.one] (chU K (0 + d))) j = cf K (addP K (chU K d) []) j
    rw [LibResMulFirstAll.cf_one_mul, cf_addP, show 0 + d = d by lib_nat]; show _ = K.add _ K.zero; lib_ring
  | a + 1, d => fun j => by
    rw [q_all K d a j, show a + d + 2 = a + (d + 2) by lib_nat, cg_sum a (d + 2) j, cf_usum K d (a + 1) j]
    lib_ring

theorem demo_cg : mulP LibInt.intR (chU LibInt.intR 1) (chU LibInt.intR 2) = [0, -2, 0, 8] := by decide

theorem demo_cg2 : addP LibInt.intR (chU LibInt.intR 1) (chU LibInt.intR 3) = [0, -2, 0, 8] := by decide

end LibChebCG

#print axioms LibChebCG.cf_U2_mul
#print axioms LibChebCG.q0
#print axioms LibChebCG.q_step
#print axioms LibChebCG.q_all
#print axioms LibChebCG.cf_usum
#print axioms LibChebCG.cg_sum
#print axioms LibChebCG.demo_cg
#print axioms LibChebCG.demo_cg2
