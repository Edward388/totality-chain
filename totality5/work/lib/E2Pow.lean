/-
  lib/E2Pow.lean — T46 shared library, cycle 618 (G349, G353): powers and e₂ of A⊗Sym²A.

  Any commutative ring:
    two_e2_pow   n×n: 2e₂(M^k) = (tr M^k)² − tr M^{2k}
    e2_cg12      A 2×2, t = tr A, d = det A: 2e₂(A⊗Sym²A) = 2(2dt⁴ − 5d²t² + 3d³)
  Lean 4 core only, no axioms.
-/
import lib.E2Lifts

namespace LibE2Pow
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibKron LibKronDetGen LibCharQuad

variable {R : Type} (K : CRing R)

theorem two_e2_pow (n : Nat) (M : Nat → Nat → R) (k : Nat) :
    K.mul (K.add K.one K.one) (e2 K n (mpow (toSemi K) n M k))
      = K.add (K.mul (trace (toSemi K) n (mpow (toSemi K) n M k)) (trace (toSemi K) n (mpow (toSemi K) n M k)))
          (K.neg (trace (toSemi K) n (mpow (toSemi K) n M (k + k)))) := by
  refine Eq.trans (LibE2Sim.two_e2 K n _) ?_
  exact congrArg (fun z => K.add _ (K.neg z))
    (sum_ext_mem (toSemi K) _ _ _ (fun i hi => (mpow_add (toSemi K) n M k k i i (LibBinom.mem_rng hi) (LibBinom.mem_rng hi)).symm))

theorem e2_cg12 (A : Nat → Nat → R) :
    K.mul (K.add K.one K.one) (e2 K (3 * 2) (fl 3 (kron K A (LibSym2.s2 K A))))
      = K.mul (K.add K.one K.one)
          (K.add (K.add (K.mul (K.add K.one K.one) (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))
                (K.mul (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))))))
              (K.neg (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one)
                (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))))
                  (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1)))))))
            (K.mul (K.add (K.add K.one K.one) K.one)
              (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))))
                (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))))) := by
  refine Eq.trans (LibE2Kron.e2_kron2 K 1 2 A (LibSym2.s2 K A)) ?_
  rw [LibE2Lifts.e2_sym2, LibE2Small.e2_two, LibSym2.tr_s2, LibGL2Inv.tr2, det_two]
  unfold det2
  lib_ring

end LibE2Pow

#print axioms LibE2Pow.two_e2_pow
#print axioms LibE2Pow.e2_cg12
