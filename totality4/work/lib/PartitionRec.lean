/-
  lib/PartitionRec.lean — T46 shared library (G969): Euler's partition recurrence (truncated ring, coefficient form).

    partition_rec   d ≤ N:  d·p_d = Σ_{k≤d} p_{d−k}·s_k        (p = coefficients of P, s = coefficients of −S)
    s_zero          s₀ = 0
    s_lambert       1 ≤ k ≤ N:  s_k = Σ_{j<n} (j+1)·[(j+1) ∣ k]   (σ₁(k) if k ≤ n)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PartitionDeriv
import lib.MacMahon

namespace LibPartitionRec
open DetChain LibRing LibSum LibSemi LibNewton LibCvAlg LibTPoly LibTPChar LibTPInv LibTPLambert LibTPLambert2 LibTPDeriv
  LibJTPFinite LibPartitionDeriv LibTPEulerLog LibMacMahon

variable {R : Type} (K : CRing R) (N n : Nat)

/-- P and −S. -/
def P : TP R N := prodF (tpR K N) (fun j => build N (gm K (j + 1))) n
def mS : TP R N := (tpR K N).neg (sum (toSemi (tpR K N)) (fun j => (tpR K N).mul (dlt K N (build N (um K (j + 1)))) (build N (gm K (j + 1)))) (rng n))

theorem partition_rec (d : Nat) (hd : d ≤ N) :
    K.mul (castN K d) (coeff K N (P K N n) d)
      = sum (toSemi K) (fun k => K.mul (coeff K N (P K N n) k) (coeff K N (mS K N n) (d - k))) (rng (d + 1)) := by
  rw [← coeff_dlt K N _ d hd]
  show coeff K N (dlt K N (prodF (tpR K N) (fun j => build N (gm K (j + 1))) n)) d = _
  rw [dlt_partition, coeff_mul K N _ _ d hd, cv_as_sum']
  rfl

theorem s_zero : coeff K N (mS K N n) 0 = K.zero := by
  unfold mS
  rw [show coeff K N ((tpR K N).neg _) 0 = K.neg (coeff K N _ 0) from coeff_build K N _ 0 (Nat.zero_le N),
    sum_ext (toSemi (tpR K N)) _ _ (fun j => logder_term K N (j + 1) (Nat.succ_pos j))]
  rw [coeff_sum K N _ 0 (Nat.zero_le N)]
  rw [sum_ext (toSemi K) _ (fun _ => K.zero) (fun j => by
    rw [show coeff K N ((tpR K N).neg _) 0 = K.neg (coeff K N _ 0) from coeff_build K N _ 0 (Nat.zero_le N),
      coeff_iota_mul K N _ _ 0 (Nat.zero_le N)]
    show K.neg (K.mul _ (coeff K N ((tpR K N).mul (build N (shN K (j + 1) (dl K K.one))) (build N (gm K (j + 1)))) 0)) = K.zero
    rw [coeff_mul K N _ _ 0 (Nat.zero_le N)]
    show K.neg (K.mul _ (K.mul (coeff K N (build N (shN K (j + 1) (dl K K.one))) 0) (coeff K N (build N (gm K (j + 1))) 0))) = K.zero
    rw [coeff_build K N _ 0 (Nat.zero_le N), shN_lo K _ (j + 1) 0 (Nat.succ_pos j)]
    lib_ring)]
  rw [show sum (toSemi K) (fun _ => K.zero) (rng n) = K.zero from sum_zero (toSemi K) _]
  lib_ring

theorem s_lambert (k : Nat) (h1 : 1 ≤ k) (hk : k ≤ N) :
    coeff K N (mS K N n) k = sum (toSemi K) (fun j => K.mul (castN K (j + 1)) (gm K (j + 1) k)) (rng n) := by
  unfold mS
  rw [show coeff K N ((tpR K N).neg _) k = K.neg (coeff K N _ k) from coeff_build K N _ k hk,
    sum_ext (toSemi (tpR K N)) _ _ (fun j => logder_term K N (j + 1) (Nat.succ_pos j)), LibSum.sum_neg (tpR K N)]
  rw [show coeff K N ((tpR K N).neg _) k = K.neg (coeff K N _ k) from coeff_build K N _ k hk]
  rw [lambert K N n (fun m => castN K m) k h1 hk]
  lib_ring

end LibPartitionRec

#print axioms LibPartitionRec.partition_rec
#print axioms LibPartitionRec.s_zero
#print axioms LibPartitionRec.s_lambert
