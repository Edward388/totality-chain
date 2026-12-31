/-
  lib/E2Kron.lean — T46 shared library, cycle 616 (G348): x² coefficient of the Kronecker product.

  any commutative ring, A (n'+1)×(n'+1), B (m'+1)×(m'+1), a = trA, b = trB, e = e₂A, f = e₂B:
    tr_sq_kron   tr((A⊗B)(A⊗B)) = tr(AA)·tr(BB)
    e2_kron2     2e₂(A⊗B) = 2(a²f + b²e − 2ef)          (if 2 is invertible then e₂(A⊗B) = a²f + b²e − 2ef)
  Lean 4 core only, no axioms.
-/
import lib.E2Sim

namespace LibE2Kron
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibKron LibKronDetGen LibCharQuad

variable {R : Type} (K : CRing R) (n' m' : Nat) (A B : Nat → Nat → R)

theorem tr_sq_kron :
    trace (toSemi K) ((m' + 1) * (n' + 1)) (mmul (toSemi K) ((m' + 1) * (n' + 1)) (fl (m' + 1) (kron K A B)) (fl (m' + 1) (kron K A B)))
      = K.mul (trace (toSemi K) (n' + 1) (mmul (toSemi K) (n' + 1) A A)) (trace (toSemi K) (m' + 1) (mmul (toSemi K) (m' + 1) B B)) := by
  rw [LibE2Sim.tr_sq, LibE2Sim.tr_sq K (n' + 1) A, LibE2Sim.tr_sq K (m' + 1) B]
  exact LibKronPowFlat.tr_fl_pow K n' m' A B 2

theorem tr_sq_e2 (n : Nat) (M : Nat → Nat → R) :
    trace (toSemi K) n (mmul (toSemi K) n M M)
      = K.add (K.mul (trace (toSemi K) n M) (trace (toSemi K) n M)) (K.neg (K.mul (K.add K.one K.one) (e2 K n M))) :=
  LibNewtonGen2.newton2 K n M

/-- **2e₂(A⊗B) = 2(a²f + b²e − 2ef).** -/
theorem e2_kron2 :
    K.mul (K.add K.one K.one) (e2 K ((m' + 1) * (n' + 1)) (fl (m' + 1) (kron K A B)))
      = K.mul (K.add K.one K.one)
          (K.add (K.add (K.mul (K.mul (trace (toSemi K) (n' + 1) A) (trace (toSemi K) (n' + 1) A)) (e2 K (m' + 1) B))
              (K.mul (K.mul (trace (toSemi K) (m' + 1) B) (trace (toSemi K) (m' + 1) B)) (e2 K (n' + 1) A)))
            (K.neg (K.mul (K.add K.one K.one) (K.mul (e2 K (n' + 1) A) (e2 K (m' + 1) B))))) := by
  refine Eq.trans (LibE2Sim.two_e2 K _ _) ?_
  rw [tr_sq_kron, LibSU2Trace.tr_kron_flat, tr_sq_e2 K (n' + 1) A, tr_sq_e2 K (m' + 1) B]
  generalize trace (toSemi K) (n' + 1) A = a; generalize trace (toSemi K) (m' + 1) B = b
  generalize e2 K (n' + 1) A = e; generalize e2 K (m' + 1) B = f
  lib_ring

end LibE2Kron

#print axioms LibE2Kron.tr_sq_kron
#print axioms LibE2Kron.e2_kron2

#print axioms LibE2Kron.tr_sq_e2
