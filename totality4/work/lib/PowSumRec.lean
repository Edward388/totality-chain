/-
  lib/PowSumRec.lean — T46 shared library, cycle 408 (G76b): linear recurrence for traces of powers of the companion matrix.

  C = LibCompanion.comp c n, C^k v = LibCompanionCH2.itv v k:
    ptr k          Σ_{i≤n} (C^k e_i)_i                 (tr C^k, column by column)
    col_shift      i ≤ n ⇒ (C^k e_i)_l = (C^{i+k} e₀)_l
    psum_rec       ptr (m + n + 1) + Σ_{k≤n} c_k ptr (m + k) = 0      (all m; recurrence for power sums of roots)
  (Apply CompanionCH2.ch_all to component i with m ↦ i + m and sum over i.)
  Lean 4 core only, no axioms.
-/
import lib.ContRev

namespace LibPowSumRec
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCompanion LibCompanionCH LibCompanionCH2

variable {R : Type} (K : CRing R) (c : Nat → R) (n : Nat)

def ptr (k : Nat) : R := sum (toSemi K) (fun i => itv K c n (ev K i) k i) (rng (n + 1))

theorem col_shift (i : Nat) (hi : i ≤ n) (k l : Nat) : itv K c n (ev K i) k l = itv K c n (ev K 0) (i + k) l := by
  rw [itv_congr K c n (ev K i) (itv K c n (ev K 0) i) (fun l => by rw [← it_itv, it_e K c n i hi]) k l, itv_shift]

/-- **p_{m+n+1} + Σ_{k≤n} c_k p_{m+k} = 0.** -/
theorem psum_rec (m : Nat) :
    K.add (ptr K c n (m + n + 1)) (sum (toSemi K) (fun k => K.mul (c k) (ptr K c n (m + k))) (rng (n + 1))) = K.zero := by
  unfold ptr
  have hs : sum (toSemi K) (fun k => K.mul (c k) (sum (toSemi K) (fun i => itv K c n (ev K i) (m + k) i) (rng (n + 1)))) (rng (n + 1))
      = sum (toSemi K) (fun i => sum (toSemi K) (fun k => K.mul (c k) (itv K c n (ev K i) (m + k) i)) (rng (n + 1))) (rng (n + 1)) := by
    refine Eq.trans (sum_ext (toSemi K) _ (fun k => sum (toSemi K) (fun i => K.mul (c k) (itv K c n (ev K i) (m + k) i)) (rng (n + 1)))
      (fun k => mul_sum (toSemi K) _ _ _) _) ?_
    exact sum_swap (toSemi K) _ _ _
  rw [hs]
  refine Eq.trans (sum_add (toSemi K) _ _ _).symm ?_
  rw [sum_ext_mem (toSemi K) _ (fun _ => K.zero) (rng (n + 1)) (fun i hi => by
    have hi' := LibBinom.mem_rng hi
    have hle : i ≤ n := Nat.le_of_lt_succ hi'
    show K.add (itv K c n (ev K i) (m + n + 1) i)
      (sum (toSemi K) (fun k => K.mul (c k) (itv K c n (ev K i) (m + k) i)) (rng (n + 1))) = K.zero
    rw [col_shift K c n i hle, sum_ext (toSemi K) _ (fun k => K.mul (c k) (itv K c n (ev K 0) (k + (i + m)) i))
      (fun k => by rw [col_shift K c n i hle, show i + (m + k) = k + (i + m) by lib_nat])]
    rw [show i + (m + n + 1) = (n + 1) + (i + m) by lib_nat]
    exact ch_all K c n (i + m) i hi')]
  exact sum_zero (toSemi K) _

end LibPowSumRec

#print axioms LibPowSumRec.col_shift
#print axioms LibPowSumRec.psum_rec
