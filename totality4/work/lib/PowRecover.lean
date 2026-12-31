/-
  lib/PowRecover.lean — T46 shared library, cycle 647 (G441–G443): recovering coefficients from power sums and similarity invariance.

  Any commutative ring, M n×n, p₁ = tr M, p₂ = tr(MM), p₃ = tr((MM)M), p₄ = tr((MM)(MM)), c = CharPolyC.c:
    rec2   2c₂ = p₁² − p₂
    rec3   6c₃ = p₁³ − 3p₁p₂ + 2p₃
    rec4   24c₄ = p₁⁴ − 6p₁²p₂ + 3p₂² + 8p₁p₃ − 6p₄
    tr4_conj   PQ = QP = I ⇒ p₄(PMQ) = p₄(M)
    conj2/3/4  similarity invariance of 2c₂, 6c₃, 24c₄ (of c_k itself if 2, 6, 24 are invertible)
  Lean 4 core only, no axioms.
-/
import lib.NewtonGen4

namespace LibPowRecover
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCharPolyC

variable {R : Type} (K : CRing R) (n : Nat)

def p1 (M : Nat → Nat → R) : R := trace (toSemi K) n M
def p2 (M : Nat → Nat → R) : R := trace (toSemi K) n (mmul (toSemi K) n M M)
def p3 (M : Nat → Nat → R) : R := trace (toSemi K) n (mmul (toSemi K) n (mmul (toSemi K) n M M) M)
def p4 (M : Nat → Nat → R) : R := trace (toSemi K) n (mmul (toSemi K) n (mmul (toSemi K) n M M) (mmul (toSemi K) n M M))

def k2 : R := K.add K.one K.one
def k3 : R := K.add (K.add K.one K.one) K.one
def k6 : R := K.mul (k2 K) (k3 K)
def k24 : R := K.mul (K.mul (k6 K) (k2 K)) (k2 K)

variable (M : Nat → Nat → R)

theorem rec2 : K.mul (k2 K) (c K 2 n M) = K.add (K.mul (p1 K n M) (p1 K n M)) (K.neg (p2 K n M)) := by
  unfold k2 p1 p2; rw [c2, LibNewtonGen2.newton2]
  generalize trace (toSemi K) n M = a; generalize LibCharQuad.e2 K n M = e; lib_ring

theorem rec3 : K.mul (k6 K) (c K 3 n M)
    = K.add (K.add (K.mul (K.mul (p1 K n M) (p1 K n M)) (p1 K n M)) (K.neg (K.mul (k3 K) (K.mul (p1 K n M) (p2 K n M))))) (K.mul (k2 K) (p3 K n M)) := by
  unfold k6 k3 k2 p1 p2 p3
  rw [LibE3Rec.c3_e3, LibNewtonGen3.newton3, LibNewtonGen2.newton2]
  generalize trace (toSemi K) n M = a; generalize LibCharQuad.e2 K n M = e; generalize LibE3Rec.e3 K n M = g; lib_ring

theorem rec4 : K.mul (k24 K) (c K 4 n M)
    = K.add (K.add (K.add (K.add (K.mul (K.mul (p1 K n M) (p1 K n M)) (K.mul (p1 K n M) (p1 K n M)))
        (K.neg (K.mul (K.mul (k2 K) (k3 K)) (K.mul (K.mul (p1 K n M) (p1 K n M)) (p2 K n M)))))
        (K.mul (k3 K) (K.mul (p2 K n M) (p2 K n M))))
        (K.mul (K.mul (k2 K) (K.mul (k2 K) (k2 K))) (K.mul (p1 K n M) (p3 K n M))))
        (K.neg (K.mul (K.mul (k2 K) (k3 K)) (p4 K n M))) := by
  unfold k24 k6 k3 k2 p1 p2 p3 p4
  rw [LibE4Rec.c4_e4, LibNewtonGen4.newton4, LibNewtonGen3.newton3, LibNewtonGen2.newton2]
  unfold LibNewtonGen4.four
  generalize trace (toSemi K) n M = a; generalize LibCharQuad.e2 K n M = e; generalize LibE3Rec.e3 K n M = g
  generalize LibE4Rec.e4 K n M = h; lib_ring

theorem quad_mpow (X : Nat → Nat → R) (i j : Nat) (hi : i < n) :
    mpow (toSemi K) n X 4 i j = mmul (toSemi K) n (mmul (toSemi K) n X X) (mmul (toSemi K) n X X) i j := by
  refine Eq.trans (LibAdj.mmul_congr_l K n _ _ X i j (fun l _ => LibE3Sim.cube_mpow K n X i l hi)) ?_
  exact LibTracePowSim.mmul_assoc' K n (mmul (toSemi K) n X X) X X i j

theorem tr4_conj (P Q : Nat → Nat → R)
    (hPQ : ∀ i j, i < n → j < n → mmul (toSemi K) n P Q i j = idM K i j)
    (hQP : ∀ i j, i < n → j < n → mmul (toSemi K) n Q P i j = idM K i j) :
    p4 K n (mmul (toSemi K) n (mmul (toSemi K) n P M) Q) = p4 K n M := by
  unfold p4
  refine Eq.trans (sum_ext_mem (toSemi K) _ _ _ (fun i hi => (quad_mpow K n _ i i (LibBinom.mem_rng hi)).symm)) ?_
  refine Eq.trans (sum_ext_mem (toSemi K) _ _ _ (fun i hi =>
    LibTracePowSim.pow_conj K n P M Q hPQ hQP 4 i i (LibBinom.mem_rng hi) (LibBinom.mem_rng hi))) ?_
  refine Eq.trans (LibTracePowSim.tr_conj K n P _ Q hQP) ?_
  exact sum_ext_mem (toSemi K) _ _ _ (fun i hi => quad_mpow K n M i i (LibBinom.mem_rng hi))

theorem conj4 (P Q : Nat → Nat → R)
    (hPQ : ∀ i j, i < n → j < n → mmul (toSemi K) n P Q i j = idM K i j)
    (hQP : ∀ i j, i < n → j < n → mmul (toSemi K) n Q P i j = idM K i j) :
    K.mul (k24 K) (c K 4 n (mmul (toSemi K) n (mmul (toSemi K) n P M) Q)) = K.mul (k24 K) (c K 4 n M) := by
  refine Eq.trans (rec4 K n (mmul (toSemi K) n (mmul (toSemi K) n P M) Q)) (Eq.trans ?_ (rec4 K n M).symm)
  rw [tr4_conj K n M P Q hPQ hQP]
  have e1 : p1 K n (mmul (toSemi K) n (mmul (toSemi K) n P M) Q) = p1 K n M := LibTracePowSim.tr_conj K n P M Q hQP
  have e2 : p2 K n (mmul (toSemi K) n (mmul (toSemi K) n P M) Q) = p2 K n M := LibE2Sim.tr_sq_conj K n P M Q hPQ hQP
  have e3 : p3 K n (mmul (toSemi K) n (mmul (toSemi K) n P M) Q) = p3 K n M := LibE3Sim.tr_cube_conj K n P M Q hPQ hQP
  rw [e1, e2, e3]

end LibPowRecover

#print axioms LibPowRecover.rec2
#print axioms LibPowRecover.rec3
#print axioms LibPowRecover.rec4
#print axioms LibPowRecover.conj4

#print axioms LibPowRecover.quad_mpow
#print axioms LibPowRecover.tr4_conj
