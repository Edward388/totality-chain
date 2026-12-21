/-
  lib/CGPow.lean — T46 shared library, cycle 549 (G243): power traces of the general Clebsch–Gordan.

  Any commutative ring, A any 2×2, d = det A:
    cg_psum   tr(A⊗Sym²A)^k = tr(Sym³A)^k + tr(d·A)^k
  (P, Q of CGGen2: tr is similarity invariant (TracePowSim.tr_conj, pow_conj), PMQ is block upper triangular (BlockPow.tr_block_pow),
   the blocks are d·A and Sym³A via mpow_congr.)
  Lean 4 core only, no axioms.
-/
import lib.CGGenCor

namespace LibCGPow
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibEulerSum LibKron LibKronDetGen LibSym2 LibSym3 LibCGGen2

variable {R : Type} (K : CRing R) (A : Nat → Nat → R)

/-- **tr(A⊗Sym²A)^k = tr(Sym³A)^k + tr(det A·A)^k.** -/
theorem cg_psum (k : Nat) :
    trace (toSemi K) (2 * 3) (mpow (toSemi K) (2 * 3) (fl 3 (kron K A (s2 K A))) k)
      = K.add (trace (toSemi K) 4 (mpow (toSemi K) 4 (s3 K A) k))
          (trace (toSemi K) 2 (mpow (toSemi K) 2 (fun i j => K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (A i j)) k)) := by
  show trace (toSemi K) 6 (mpow (toSemi K) 6 (M6 K A) k) = _
  have e0 : trace (toSemi K) 6 (mpow (toSemi K) 6 (M6 K A) k)
      = trace (toSemi K) 6 (mpow (toSemi K) 6 (mmul (toSemi K) 6 (mmul (toSemi K) 6 (Pm K) (M6 K A)) (Qm K)) k) := by
    rw [← LibTracePowSim.tr_conj K 6 (Pm K) (mpow (toSemi K) 6 (M6 K A) k) (Qm K) (qp K)]
    exact LibTracePow34.trace_congr K 6 _ _ (fun i hi =>
      (LibTracePowSim.pow_conj K 6 (Pm K) (M6 K A) (Qm K) (pq K) (qp K) k i i hi hi).symm)
  rw [e0]
  show trace (toSemi K) (2 + 4) (mpow (toSemi K) (2 + 4) (mmul (toSemi K) 6 (mmul (toSemi K) 6 (Pm K) (M6 K A)) (Qm K)) k) = _
  rw [LibBlockPow.tr_block_pow K 2 4 _ (fun s j hs hj => conj_low K A (2 + s) j (Nat.le_add_right 2 s) (Nat.add_lt_add_left hs 2) hj) k]
  have e1 := LibTracePow34.trace_congr K 2 _ _ (fun i hi =>
    LibTracePowSim.mpow_congr K 2 _ (fun i j => K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (A i j))
      (fun i j hi hj => conj_tl K A i j hi hj) k i i hi hi)
  have e2 := LibTracePow34.trace_congr K 4 _ _ (fun i hi =>
    LibTracePowSim.mpow_congr K 4 _ (s3 K A) (fun i j hi hj => conj_br K A i j hi hj) k i i hi hi)
  rw [e1, e2]
  generalize trace (toSemi K) 4 (mpow (toSemi K) 4 (s3 K A) k) = U
  generalize trace (toSemi K) 2 (mpow (toSemi K) 2 (fun i j => K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (A i j)) k) = W
  lib_ring

end LibCGPow

#print axioms LibCGPow.cg_psum
