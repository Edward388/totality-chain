/-
  lib/E2Sim.lean — T46 shared library, cycle 616 (G347): similarity invariance of e₂ (via traces).

  any commutative ring, n×n, PQ = QP = I (in range):
    sq_mpow      M² (mpow 2) = MM (entrywise)
    tr_sq_conj   tr((PMQ)(PMQ)) = tr(MM)
    two_e2       2e₂(M) = (tr M)² − tr(MM)        (NewtonGen2)
    e2_conj2     2e₂(PMQ) = 2e₂(M)               (if 2 is invertible then e₂(PMQ) = e₂(M))
  Lean 4 core only, no axioms.
-/
import lib.NewtonGen2

namespace LibE2Sim
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCharQuad

variable {R : Type} (K : CRing R) (n : Nat)

theorem sq_mpow (X : Nat → Nat → R) (i j : Nat) (hi : i < n) :
    mpow (toSemi K) n X 2 i j = mmul (toSemi K) n X X i j :=
  LibAdj.mmul_congr_l K n _ _ X i j (fun l _ => mmul_ident_l (toSemi K) n X hi l)

theorem tr_sq (X : Nat → Nat → R) :
    trace (toSemi K) n (mmul (toSemi K) n X X) = trace (toSemi K) n (mpow (toSemi K) n X 2) :=
  sum_ext_mem (toSemi K) _ _ _ (fun i hi => (sq_mpow K n X i i (LibBinom.mem_rng hi)).symm)

theorem tr_sq_conj (P M Q : Nat → Nat → R)
    (hPQ : ∀ i j, i < n → j < n → mmul (toSemi K) n P Q i j = idM K i j)
    (hQP : ∀ i j, i < n → j < n → mmul (toSemi K) n Q P i j = idM K i j) :
    trace (toSemi K) n (mmul (toSemi K) n (mmul (toSemi K) n (mmul (toSemi K) n P M) Q) (mmul (toSemi K) n (mmul (toSemi K) n P M) Q))
      = trace (toSemi K) n (mmul (toSemi K) n M M) := by
  refine Eq.trans (tr_sq K n _) ?_
  refine Eq.trans (sum_ext_mem (toSemi K) _ _ _ (fun i hi =>
    LibTracePowSim.pow_conj K n P M Q hPQ hQP 2 i i (LibBinom.mem_rng hi) (LibBinom.mem_rng hi))) ?_
  refine Eq.trans (LibTracePowSim.tr_conj K n P _ Q hQP) ?_
  exact (tr_sq K n M).symm

theorem two_e2 (M : Nat → Nat → R) :
    K.mul (K.add K.one K.one) (e2 K n M)
      = K.add (K.mul (trace (toSemi K) n M) (trace (toSemi K) n M)) (K.neg (trace (toSemi K) n (mmul (toSemi K) n M M))) := by
  rw [LibNewtonGen2.newton2]
  generalize trace (toSemi K) n M = t; generalize e2 K n M = e
  lib_ring

/-- **2e₂(PMQ) = 2e₂(M).** -/
theorem e2_conj2 (P M Q : Nat → Nat → R)
    (hPQ : ∀ i j, i < n → j < n → mmul (toSemi K) n P Q i j = idM K i j)
    (hQP : ∀ i j, i < n → j < n → mmul (toSemi K) n Q P i j = idM K i j) :
    K.mul (K.add K.one K.one) (e2 K n (mmul (toSemi K) n (mmul (toSemi K) n P M) Q))
      = K.mul (K.add K.one K.one) (e2 K n M) := by
  refine Eq.trans (two_e2 K n (mmul (toSemi K) n (mmul (toSemi K) n P M) Q)) (Eq.trans ?_ (two_e2 K n M).symm)
  rw [tr_sq_conj K n P M Q hPQ hQP, LibTracePowSim.tr_conj K n P M Q hQP]

end LibE2Sim

#print axioms LibE2Sim.tr_sq_conj
#print axioms LibE2Sim.e2_conj2

#print axioms LibE2Sim.sq_mpow
#print axioms LibE2Sim.tr_sq
#print axioms LibE2Sim.two_e2
