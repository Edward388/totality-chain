/-
  lib/CompanionCH3.lean — T46 shared library, cycle 387 (G61): Cayley–Hamilton on an arbitrary vector.

  C = LibCompanion.comp c n, itv v k = C^k v:
    itv_lin     i ≤ n ⇒ (C^k v)_i = Σ_{j≤n} v_j (C^k e_j)_i
    ch_any      i ≤ n ⇒ (C^{n+1} v + Σ_{k≤n} c_k C^k v)_i = 0      (p(C) = 0)
  (CompanionCH2.ch_ej extended linearly.)
  Lean 4 core only, no axioms.
-/
import lib.CompanionTr

namespace LibCompanionCH3
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCompanion LibCompanionCH LibCompanionCH2

variable {R : Type} (K : CRing R) (c : Nat → R) (n : Nat)

theorem itv_lin (v : Nat → R) : ∀ k i, i < n + 1 →
    itv K c n v k i = sum (toSemi K) (fun j => K.mul (v j) (itv K c n (ev K j) k i)) (rng (n + 1))
  | 0, i, hi => by
    show v i = sum (toSemi K) (fun j => K.mul (v j) (indK (toSemi K) (decide (i = j)))) (rng (n + 1))
    rw [sum_ext (toSemi K) _ (fun j => K.mul (indK (toSemi K) (decide (j = i))) (v j)) (fun j => by
      rw [LibGS.decide_congr (p := i = j) (q := j = i) Eq.symm Eq.symm]; exact K.mul_comm _ _)]
    exact (LibDetKernel.pick_rng K (n + 1) i hi v).symm
  | k + 1, i, _ => by
    show sum (toSemi K) (fun l => K.mul (comp K c n i l) (itv K c n v k l)) (rng (n + 1))
      = sum (toSemi K) (fun j => K.mul (v j)
          (sum (toSemi K) (fun l => K.mul (comp K c n i l) (itv K c n (ev K j) k l)) (rng (n + 1)))) (rng (n + 1))
    rw [sum_ext_mem (toSemi K) _ (fun l => sum (toSemi K) (fun j => K.mul (comp K c n i l)
        (K.mul (v j) (itv K c n (ev K j) k l))) (rng (n + 1))) (rng (n + 1)) (fun l hl => by
      rw [itv_lin v k l (LibBinom.mem_rng hl)]
      exact mul_sum (toSemi K) (comp K c n i l) _ _)]
    rw [sum_swap (toSemi K)]
    exact sum_ext (toSemi K) _ _ (fun j => by
      refine Eq.trans ?_ (mul_sum (toSemi K) (v j) (fun l => K.mul (comp K c n i l) (itv K c n (ev K j) k l)) (rng (n + 1))).symm
      exact sum_ext (toSemi K) _ _ (fun l => by show K.mul _ (K.mul _ _) = K.mul _ (K.mul _ _); lib_ring) _) _

/-- **p(C) v = 0** (entries i ≤ n, any v). -/
theorem ch_any (v : Nat → R) (i : Nat) (hi : i < n + 1) :
    K.add (itv K c n v (n + 1) i) (sum (toSemi K) (fun k => K.mul (c k) (itv K c n v k i)) (rng (n + 1))) = K.zero := by
  have hA := itv_lin K c n v (n + 1) i hi
  have hB : sum (toSemi K) (fun k => K.mul (c k) (itv K c n v k i)) (rng (n + 1))
      = sum (toSemi K) (fun j => K.mul (v j)
          (sum (toSemi K) (fun k => K.mul (c k) (itv K c n (ev K j) k i)) (rng (n + 1)))) (rng (n + 1)) := by
    rw [sum_ext (toSemi K) _ (fun k => sum (toSemi K) (fun j => K.mul (v j) (K.mul (c k) (itv K c n (ev K j) k i))) (rng (n + 1)))
      (fun k => by
        rw [itv_lin K c n v k i hi]
        refine Eq.trans (mul_sum (toSemi K) (c k) _ _) ?_
        exact sum_ext (toSemi K) _ _ (fun j => by show K.mul _ (K.mul _ _) = K.mul _ (K.mul _ _); lib_ring) _)]
    rw [sum_swap (toSemi K)]
    exact sum_ext (toSemi K) _ _ (fun j => (mul_sum (toSemi K) (v j) _ _).symm) _
  rw [hA, hB]
  refine Eq.trans (sum_add (toSemi K) _ _ _).symm ?_
  rw [sum_ext_mem (toSemi K) _ (fun _ => K.zero) (rng (n + 1)) (fun j hj => by
    show K.add (K.mul (v j) (itv K c n (ev K j) (n + 1) i))
        (K.mul (v j) (sum (toSemi K) (fun k => K.mul (c k) (itv K c n (ev K j) k i)) (rng (n + 1)))) = K.zero
    rw [show K.add (K.mul (v j) (itv K c n (ev K j) (n + 1) i))
        (K.mul (v j) (sum (toSemi K) (fun k => K.mul (c k) (itv K c n (ev K j) k i)) (rng (n + 1))))
      = K.mul (v j) (K.add (itv K c n (ev K j) (n + 1) i)
        (sum (toSemi K) (fun k => K.mul (c k) (itv K c n (ev K j) k i)) (rng (n + 1)))) by lib_ring,
      ch_ej K c n j i (Nat.le_of_lt_succ (LibBinom.mem_rng hj)) hi]
    lib_ring)]
  exact sum_zero (toSemi K) _

end LibCompanionCH3

#print axioms LibCompanionCH3.itv_lin
#print axioms LibCompanionCH3.ch_any
