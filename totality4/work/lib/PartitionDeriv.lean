/-
  lib/PartitionDeriv.lean — T46 shared library (G968): Euler derivative of the partition generating function.

    dlt_partition   if P = Π_{j<n}(1 − X^{j+1})⁻¹ then δP = P·(−S),  S = Σ_{j<n} δ(1 − X^{j+1})·(1 − X^{j+1})⁻¹  (the coefficients of S are −σ₁)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TPEulerLog2

namespace LibPartitionDeriv
open DetChain LibRing LibSum LibSemi LibTPoly LibTPChar LibTPInv LibTPLambert LibTPDeriv LibTPLogDeriv LibJTPFinite LibTPEulerLog2

variable {R : Type} (K : CRing R) (N : Nat)

theorem dlt_partition (n : Nat) :
    dlt K N (prodF (tpR K N) (fun j => build N (gm K (j + 1))) n)
      = (tpR K N).mul (prodF (tpR K N) (fun j => build N (gm K (j + 1))) n)
          ((tpR K N).neg (sum (toSemi (tpR K N)) (fun j => (tpR K N).mul (dlt K N (build N (um K (j + 1)))) (build N (gm K (j + 1)))) (rng n))) := by
  have hgu : ∀ j, (tpR K N).mul (build N (gm K (j + 1))) (build N (um K (j + 1))) = (tpR K N).one := by
    intro j; rw [(tpR K N).mul_comm]; exact um_gm_one K N (j + 1) (Nat.succ_pos j)
  rw [dlt_prodF K N _ _ hgu n, ← LibSum.sum_neg (tpR K N)]
  refine congrArg ((tpR K N).mul _) (sum_ext (toSemi (tpR K N)) _ _ (fun j => ?_) _)
  rw [dlt_inv K N _ _ (um_gm_one K N (j + 1) (Nat.succ_pos j))]
  have h := um_gm_one K N (j + 1) (Nat.succ_pos j)
  generalize build N (um K (j + 1)) = u at h ⊢
  generalize build N (gm K (j + 1)) = g at h ⊢
  generalize dlt K N u = du
  have e : (tpR K N).mul ((tpR K N).neg ((tpR K N).mul ((tpR K N).mul g g) du)) u
      = (tpR K N).neg ((tpR K N).mul ((tpR K N).mul du g) ((tpR K N).mul u g)) := by lib_ring
  rw [e, h]; lib_ring

end LibPartitionDeriv

#print axioms LibPartitionDeriv.dlt_partition
