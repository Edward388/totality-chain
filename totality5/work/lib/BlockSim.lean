/-
  lib/BlockSim.lean — T46 shared library, cycle 557: similarity + block upper-triangular = local-factor decomposition (the method of CGGen2·Sym22·A3Gen·AAA as a general tool).

  Any commutative ring, M ((n+m)×(n+m)), P, Q with PQ = I (within range), C = PMQ:
    block_sim_euler   C_{n+s, j} = 0 (s < m, j < n),  C_{ij} = X_{ij} (i, j < n),  C_{n+i, n+j} = Y_{ij} (i, j < m)
                      ⇒ det(I − xM) = det(I − xX) · det(I − xY)
    block_sim_psum    if moreover QP = I then tr M^k = tr X^k + tr Y^k
  (SimInv.det_sim + BlockEuler; TracePowSim + BlockPow.)
  Lean 4 core only, no axioms.
-/
import lib.CGPow

namespace LibBlockSim
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibEulerSum

variable {R : Type} (K : CRing R) (n m : Nat) (M P Q X Y : Nat → Nat → R)
  (hPQ : ∀ i j, i < n + m → j < n + m → mmul (toSemi K) (n + m) P Q i j = idM K i j)
  (hlow : ∀ s j, s < m → j < n → mmul (toSemi K) (n + m) (mmul (toSemi K) (n + m) P M) Q (n + s) j = K.zero)
  (hX : ∀ i j, i < n → j < n → mmul (toSemi K) (n + m) (mmul (toSemi K) (n + m) P M) Q i j = X i j)
  (hY : ∀ i j, i < m → j < m → mmul (toSemi K) (n + m) (mmul (toSemi K) (n + m) P M) Q (n + i) (n + j) = Y i j)

include hPQ hlow hX hY in
/-- **det(I − xM) = det(I − xX) det(I − xY).** -/
theorem block_sim_euler (x : R) : det K (n + m) (imx K M x) = K.mul (det K n (imx K X x)) (det K m (imx K Y x)) := by
  rw [← LibSimInv.det_sim K (n + m) P M Q x hPQ]
  refine Eq.trans (LibBlockEuler.block_euler K n m (mmul (toSemi K) (n + m) (mmul (toSemi K) (n + m) P M) Q) x (fun i j hi hi' hj => by
    obtain ⟨s, rfl⟩ := LibNatSub.le_ex hi
    exact hlow s j (Nat.lt_of_add_lt_add_left hi') hj)) ?_
  have e1 : det K n (imx K (mmul (toSemi K) (n + m) (mmul (toSemi K) (n + m) P M) Q) x) = det K n (imx K X x) :=
    det_ext K n _ _ (fun i j hi hj => by
      show K.add (idM K i j) (K.neg (K.mul x (mmul (toSemi K) (n + m) (mmul (toSemi K) (n + m) P M) Q i j))) = _
      rw [hX i j hi hj]; rfl)
  have e2 : det K m (imx K (fun i j => mmul (toSemi K) (n + m) (mmul (toSemi K) (n + m) P M) Q (n + i) (n + j)) x)
      = det K m (imx K Y x) :=
    det_ext K m _ _ (fun i j hi hj => by
      show K.add (idM K i j) (K.neg (K.mul x (mmul (toSemi K) (n + m) (mmul (toSemi K) (n + m) P M) Q (n + i) (n + j)))) = _
      rw [hY i j hi hj]; rfl)
  rw [e1, e2]

include hPQ hlow hX hY in
/-- **tr M^k = tr X^k + tr Y^k** (also assuming QP = I). -/
theorem block_sim_psum (hQP : ∀ i j, i < n + m → j < n + m → mmul (toSemi K) (n + m) Q P i j = idM K i j) (k : Nat) :
    trace (toSemi K) (n + m) (mpow (toSemi K) (n + m) M k)
      = K.add (trace (toSemi K) n (mpow (toSemi K) n X k)) (trace (toSemi K) m (mpow (toSemi K) m Y k)) := by
  have e0 : trace (toSemi K) (n + m) (mpow (toSemi K) (n + m) M k)
      = trace (toSemi K) (n + m) (mpow (toSemi K) (n + m) (mmul (toSemi K) (n + m) (mmul (toSemi K) (n + m) P M) Q) k) := by
    rw [← LibTracePowSim.tr_conj K (n + m) P (mpow (toSemi K) (n + m) M k) Q hQP]
    exact LibTracePow34.trace_congr K (n + m) _ _ (fun i hi =>
      (LibTracePowSim.pow_conj K (n + m) P M Q hPQ hQP k i i hi hi).symm)
  rw [e0, LibBlockPow.tr_block_pow K n m _ hlow k,
    LibTracePow34.trace_congr K n _ _ (fun i hi => LibTracePowSim.mpow_congr K n _ X hX k i i hi hi),
    LibTracePow34.trace_congr K m _ _ (fun i hi => LibTracePowSim.mpow_congr K m _ Y hY k i i hi hi)]

end LibBlockSim

#print axioms LibBlockSim.block_sim_euler
#print axioms LibBlockSim.block_sim_psum
