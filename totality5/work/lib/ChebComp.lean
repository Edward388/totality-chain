/-
  lib/ChebComp.lean — T46 shared library: composition of Chebyshev polynomials, coefficientwise, over any
  commutative ring:
    comp_T0, comp_T1   T_0 ∘ q ≡ 1, T_1 ∘ q ≡ q
    cheb_comp          T_m ∘ T_n ≡ T_(m n)        (two-step induction on m with lib/ChebPoly.prod_formula)
    demo_cc            T_2 ∘ T_3 = T_6 over Int, up to trailing zeros
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ChebPoly

namespace LibChebComp
open DetChain LibRing LibPoly LibSylvRes LibSylvScal LibCfMul LibCfRing LibResCoprime LibPolyComp LibCompLaws
  LibChebPoly

variable {R : Type} (K : CRing R)

theorem comp_T0 (q : List R) : CEq K (compP K q (chT K 0)) [K.one] := fun j => by
  show cf K (compP K q [K.one]) j = _
  rw [cf_compP_cons, cf_mulP_zero_r K q (compP K q []) (fun _ => rfl)]; lib_ring

theorem comp_T1 (q : List R) : CEq K (compP K q (chT K 1)) q := fun j => by
  show cf K (compP K q [K.zero, K.one]) j = _
  rw [cf_compP_cons, cf_single0, cf_mulP_congr K q q (compP K q [K.one]) [K.one] (fun _ => rfl) (comp_T0 K q),
    LibResMulFirstAll.cf_mulP_comm, LibResMulFirstAll.cf_one_mul]; lib_ring

theorem comp_step (q : List R) (m n : Nat) (h0 : CEq K (compP K q (chT K m)) (chT K (m * n)))
    (h1 : CEq K (compP K q (chT K (m + 1))) (chT K (n + m * n))) (hq : CEq K q (chT K n)) :
    CEq K (compP K q (chT K (m + 2))) (chT K (n + n + m * n)) := fun j => by
  show cf K (compP K q (addP K (K.zero :: mulC K (two K) (chT K (m + 1))) (mulC K (K.neg K.one) (chT K m)))) j = _
  rw [compP_add, cf_addP, cf_compP_cons, cf_single0, compP_mulC, cf_mulC, h0,
    cf_mulP_congr K q (chT K n) _ (mulC K (two K) (chT K (n + m * n))) hq
      (fun i => (compP_mulC K q (two K) (chT K (m + 1)) i).trans (by rw [cf_mulC, cf_mulC, h1 i])) j,
    LibResMulFirstAll.cf_mulP_comm, cf_mulP_mulC, LibResMulFirstAll.cf_mulP_comm,
    (pf_pair K n).1 (m * n) j]
  lib_ring

theorem cheb_pair (n : Nat) : ∀ m : Nat,
    And (CEq K (compP K (chT K n) (chT K m)) (chT K (m * n))) (CEq K (compP K (chT K n) (chT K (m + 1))) (chT K ((m + 1) * n)))
  | 0 => ⟨fun j => by rw [comp_T0, show 0 * n = 0 by lib_nat]; rfl,
          fun j => by rw [comp_T1, show (0 + 1) * n = n by lib_nat]⟩
  | m + 1 => by
    have ih := cheb_pair n m
    refine ⟨ih.2, fun j => ?_⟩
    have h1 : CEq K (compP K (chT K n) (chT K (m + 1))) (chT K (n + m * n)) := fun i => by
      rw [ih.2 i, show (m + 1) * n = n + m * n by lib_nat]
    rw [comp_step K (chT K n) m n ih.1 h1 (fun _ => rfl) j, show m + 1 + 1 = m + 2 from rfl,
      show (m + 2) * n = n + n + m * n by lib_nat]

/-- **Chebyshev composition.** `T_m ∘ T_n ≡ T_(m n)`, coefficientwise. -/
theorem cheb_comp (m n : Nat) : CEq K (compP K (chT K n) (chT K m)) (chT K (m * n)) := (cheb_pair K n m).1

theorem demo_cc : compP LibInt.intR (chT LibInt.intR 3) (chT LibInt.intR 2) = [-1, 0, 18, 0, -48, 0, 32, 0, 0, 0] := by decide

theorem demo_t6 : chT LibInt.intR 6 = [-1, 0, 18, 0, -48, 0, 32] := by decide

end LibChebComp

#print axioms LibChebComp.comp_T0
#print axioms LibChebComp.comp_T1
#print axioms LibChebComp.comp_step
#print axioms LibChebComp.cheb_pair
#print axioms LibChebComp.cheb_comp
#print axioms LibChebComp.demo_cc
#print axioms LibChebComp.demo_t6
