/-
  lib/E3Sim.lean — T46 shared library, cycle 619 (G378): similarity invariance of the x³ coefficient (6× form).

  any commutative ring, n×n, PQ = QP = I (in range):
    cube_mpow     M³ (mpow 3) = (MM)M (entrywise)
    tr_cube_conj  tr((PMQ)³) = tr(M³)
    e3_conj6      6e3(PMQ) = 6e3(M)        (if 6 is invertible then c₃(PMQ) = c₃(M))
  Lean 4 core only, no axioms.
-/
import lib.E3Small

namespace LibE3Sim
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCharQuad LibE3Rec

variable {R : Type} (K : CRing R) (n : Nat)

theorem cube_mpow (X : Nat → Nat → R) (i j : Nat) (hi : i < n) :
    mpow (toSemi K) n X 3 i j = mmul (toSemi K) n (mmul (toSemi K) n X X) X i j :=
  LibAdj.mmul_congr_l K n _ _ X i j (fun l _ => LibE2Sim.sq_mpow K n X i l hi)

theorem tr_cube (X : Nat → Nat → R) :
    trace (toSemi K) n (mmul (toSemi K) n (mmul (toSemi K) n X X) X) = trace (toSemi K) n (mpow (toSemi K) n X 3) :=
  sum_ext_mem (toSemi K) _ _ _ (fun i hi => (cube_mpow K n X i i (LibBinom.mem_rng hi)).symm)

theorem tr_cube_conj (P M Q : Nat → Nat → R)
    (hPQ : ∀ i j, i < n → j < n → mmul (toSemi K) n P Q i j = idM K i j)
    (hQP : ∀ i j, i < n → j < n → mmul (toSemi K) n Q P i j = idM K i j) :
    trace (toSemi K) n (mmul (toSemi K) n (mmul (toSemi K) n (mmul (toSemi K) n (mmul (toSemi K) n P M) Q) (mmul (toSemi K) n (mmul (toSemi K) n P M) Q)) (mmul (toSemi K) n (mmul (toSemi K) n P M) Q))
      = trace (toSemi K) n (mmul (toSemi K) n (mmul (toSemi K) n M M) M) := by
  refine Eq.trans (tr_cube K n _) ?_
  refine Eq.trans (sum_ext_mem (toSemi K) _ _ _ (fun i hi =>
    LibTracePowSim.pow_conj K n P M Q hPQ hQP 3 i i (LibBinom.mem_rng hi) (LibBinom.mem_rng hi))) ?_
  refine Eq.trans (LibTracePowSim.tr_conj K n P _ Q hQP) ?_
  exact (tr_cube K n M).symm

/-- **6e3(PMQ) = 6e3(M).** -/
theorem e3_conj6 (P M Q : Nat → Nat → R)
    (hPQ : ∀ i j, i < n → j < n → mmul (toSemi K) n P Q i j = idM K i j)
    (hQP : ∀ i j, i < n → j < n → mmul (toSemi K) n Q P i j = idM K i j) :
    K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) (e3 K n (mmul (toSemi K) n (mmul (toSemi K) n P M) Q))
      = K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) (e3 K n M) := by
  have hX := LibNewtonGen3.newton3 K n (mmul (toSemi K) n (mmul (toSemi K) n P M) Q)
  have hM := LibNewtonGen3.newton3 K n M
  have h2 := LibE2Sim.e2_conj2 K n P M Q hPQ hQP
  rw [tr_cube_conj K n P M Q hPQ hQP, LibTracePowSim.tr_conj K n P M Q hQP] at hX
  generalize e3 K n (mmul (toSemi K) n (mmul (toSemi K) n P M) Q) = x3 at hX ⊢
  generalize e2 K n (mmul (toSemi K) n (mmul (toSemi K) n P M) Q) = x2 at hX h2 ⊢
  generalize e3 K n M = m3 at hM ⊢
  generalize e2 K n M = m2 at hM h2 ⊢
  generalize trace (toSemi K) n M = t at hX hM
  generalize trace (toSemi K) n (mmul (toSemi K) n (mmul (toSemi K) n M M) M) = c at hX hM
  -- 6x3 = 2(c − t³) + 3t·(2x2), and m3 has the same form
  have ex : K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) x3
      = K.add (K.mul (K.add K.one K.one) (K.add c (K.neg (K.mul (K.mul t t) t))))
          (K.mul (K.add (K.add K.one K.one) K.one) (K.mul t (K.mul (K.add K.one K.one) x2))) := by
    rw [hX]; lib_ring
  have em : K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) m3
      = K.add (K.mul (K.add K.one K.one) (K.add c (K.neg (K.mul (K.mul t t) t))))
          (K.mul (K.add (K.add K.one K.one) K.one) (K.mul t (K.mul (K.add K.one K.one) m2))) := by
    rw [hM]; lib_ring
  rw [ex, em, h2]

end LibE3Sim

#print axioms LibE3Sim.tr_cube_conj
#print axioms LibE3Sim.e3_conj6

#print axioms LibE3Sim.cube_mpow
#print axioms LibE3Sim.tr_cube
