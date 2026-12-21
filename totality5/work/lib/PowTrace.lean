/-
  lib/PowTrace.lean — T46 shared library, cycle 409 (G76a): column iteration and matrix powers.

  C = LibCompanion.comp c n:
    mpow_itv     l, i ≤ n ⇒ (C^k)_{li} = (C^k e_i)_l          (Matrix.mpow and CompanionCH2.itv)
    ptr_trace    PowSumRec.ptr k = tr (C^k)
    trace_rec    tr C^{m+n+1} + Σ_{k≤n} c_k tr C^{m+k} = 0       (PowSumRec.psum_rec as a matrix trace)
  Lean 4 core only, no axioms.
-/
import lib.PowSumRec

namespace LibPowTrace
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCompanion LibCompanionCH LibCompanionCH2

variable {R : Type} (K : CRing R) (c : Nat → R) (n : Nat)

theorem mpow_itv : ∀ k l i, l < n + 1 → i < n + 1 →
    mpow (toSemi K) (n + 1) (comp K c n) k l i = itv K c n (ev K i) k l
  | 0, _, _, _, _ => rfl
  | k + 1, l, i, hl, hi => by
    show sum (toSemi K) (fun j => K.mul (mpow (toSemi K) (n + 1) (comp K c n) k l j) (comp K c n j i)) (rng (n + 1)) = _
    rw [sum_ext_mem (toSemi K) _ (fun j => K.mul (comp K c n j i) (itv K c n (ev K j) k l)) (rng (n + 1)) (fun j hj => by
      rw [mpow_itv k l j hl (LibBinom.mem_rng hj)]; exact K.mul_comm _ _)]
    rw [← LibCompanionCH3.itv_lin K c n (fun j => comp K c n j i) k l hl]
    rw [itv_congr K c n (fun j => comp K c n j i) (itv K c n (ev K i) 1) (fun j => (mul_e K c n i hi j).symm) k l,
      itv_shift, Nat.add_comm 1 k]

theorem ptr_trace (k : Nat) :
    LibPowSumRec.ptr K c n k = trace (toSemi K) (n + 1) (mpow (toSemi K) (n + 1) (comp K c n) k) :=
  sum_ext_mem (toSemi K) _ _ (rng (n + 1)) (fun i hi =>
    (mpow_itv K c n k i i (LibBinom.mem_rng hi) (LibBinom.mem_rng hi)).symm)

/-- **tr C^{m+n+1} + Σ_{k≤n} c_k tr C^{m+k} = 0.** -/
theorem trace_rec (m : Nat) :
    K.add (trace (toSemi K) (n + 1) (mpow (toSemi K) (n + 1) (comp K c n) (m + n + 1)))
      (sum (toSemi K) (fun k => K.mul (c k) (trace (toSemi K) (n + 1) (mpow (toSemi K) (n + 1) (comp K c n) (m + k)))) (rng (n + 1)))
      = K.zero := by
  rw [← ptr_trace, sum_ext (toSemi K) _ _ (fun k => by rw [← ptr_trace])]
  exact LibPowSumRec.psum_rec K c n m

end LibPowTrace

#print axioms LibPowTrace.mpow_itv
#print axioms LibPowTrace.ptr_trace
#print axioms LibPowTrace.trace_rec
