/-
  hodge/OctUC5L.lean — HODGE goal HC-T1d-2c-4 (uniform continuity of the lower derivative, vertex lists of length
  <= 5): the distance clause of hodge/OctUC5 for any vertex list of length at most 5, with delta = e/512, from the
  half-step bounds of hodge/OctUC3L.
    lo_der_close
  Lean 4 core plus hodge/OctUC3L, hodge/OctUC5. Proofs by hand.
-/
import hodge.OctUC3L
import hodge.OctUC5

namespace OctUC5L
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap P1OctPt P1OctBox P1OctC1 TriangPt0 SimpConv SimpUnit AffDiff
  DistCst OctUC2 OctUC3 OctUC4 OctUC5

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "F4" => A (A ratR.one ratR.one) (A ratR.one ratR.one)
local notation "F8" => A F4 F4
local notation "F16" => A (A F4 F4) (A F4 F4)
local notation "T2" => A ratR.one ratR.one

/-- **Distance clause for the lower derivative, vertex lists of length at most 5.** -/
theorem lo_der_close (s : Simp) (hs : s.length ≤ 5) (b : Nat) (e : Q) (he : ratPos.nn e) (u v : List Q) (d : Nat)
    (hu : InSimplex d u) (hv : InSimplex d v) (hc : CloseL u v (M Bisect.c2 (mulQ (mulQ e c16) c16))) :
    VDist ((loD (qOf s u) (dq s b) (mOf s u) (dm s b)).map cst) ((loD (qOf s v) (dq s b) (mOf s v) (dm s b)).map cst) e := by
  have hl : u.length = v.length := hu.1.trans hv.1.symm
  have q1 := OctUC3L.dq1_h s hs _ u v hl hc
  have q2 := OctUC3L.dq2_h s hs _ u v hl hc
  have m0 := OctUC3L.dm_h s hs _ u v hl hc
  have h16 : ratPos.nn (M F16 (M (mulQ (mulQ e c16) c16) (mulQ (mulQ e c16) c16))) :=
    ratPos.nn_mul _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ f4_nn f4_nn) (ratPos.nn_add _ _ f4_nn f4_nn)) (ratPos.nn_sq _)
  refine ⟨rfl, fun i hi => ?_⟩
  match i, hi with
  | 0, _ =>
    apply dist_cst _ _ e he
    show ratPos.nn (A (M e e) (N (A
      (M (A (A (M (A (mOf s u) (mOf s u)) (dq s b).1) (M (A (dm s b) (dm s b)) (qOf s u).1))
            (N (A (M (A (mOf s v) (mOf s v)) (dq s b).1) (M (A (dm s b) (dm s b)) (qOf s v).1))))
         (A (A (M (A (mOf s u) (mOf s u)) (dq s b).1) (M (A (dm s b) (dm s b)) (qOf s u).1))
            (N (A (M (A (mOf s v) (mOf s v)) (dq s b).1) (M (A (dm s b) (dm s b)) (qOf s v).1)))))
      (M (A (A (M (A (mOf s u) (mOf s u)) (N (dq s b).2)) (M (A (dm s b) (dm s b)) (N (qOf s u).2)))
            (N (A (M (A (mOf s v) (mOf s v)) (N (dq s b).2)) (M (A (dm s b) (dm s b)) (N (qOf s v).2)))))
         (A (A (M (A (mOf s u) (mOf s u)) (N (dq s b).2)) (M (A (dm s b) (dm s b)) (N (qOf s u).2)))
            (N (A (M (A (mOf s v) (mOf s v)) (N (dq s b).2)) (M (A (dm s b) (dm s b)) (N (qOf s v).2)))))))))
    apply budget e (M c16 c16) (M big big) _ _ cB kd0
    rw [dd, k0_id, r0_id, r0_id]
    have q2' : ratPos.nn (A (M F16 (M (mulQ (mulQ e c16) c16) (mulQ (mulQ e c16) c16)))
        (N (M (A (N (qOf s u).2) (N (N (qOf s v).2))) (A (N (qOf s u).2) (N (N (qOf s v).2)))))) := by
      rw [neg_diff]; exact q2
    exact ratPos.nn_add _ _
      (dbl_bound _ _ _ _ (prod_bound _ _ _ _ m0 (d1_le s b) h16) (prod_bound _ _ _ _ q1 (edge_e s b) h16))
      (dbl_bound _ _ _ _ (prod_bound _ _ _ _ m0 (d2_le s b) h16) (prod_bound _ _ _ _ q2' (edge_e s b) h16))
  | 1, _ =>
    apply dist_cst _ _ e he
    show ratPos.nn (A (M e e) (N (A
      (M (A (A (A (A (A (M (qOf s u).1 (dq s b).1) (M (qOf s u).2 (dq s b).2)) (A (M (qOf s u).1 (dq s b).1) (M (qOf s u).2 (dq s b).2)))
                    (A (A (M (qOf s u).1 (dq s b).1) (M (qOf s u).2 (dq s b).2)) (A (M (qOf s u).1 (dq s b).1) (M (qOf s u).2 (dq s b).2))))
                 (N (A (dm s b) (dm s b))))
            (N (A (A (A (A (M (qOf s v).1 (dq s b).1) (M (qOf s v).2 (dq s b).2)) (A (M (qOf s v).1 (dq s b).1) (M (qOf s v).2 (dq s b).2)))
                    (A (A (M (qOf s v).1 (dq s b).1) (M (qOf s v).2 (dq s b).2)) (A (M (qOf s v).1 (dq s b).1) (M (qOf s v).2 (dq s b).2))))
                 (N (A (dm s b) (dm s b))))))
         (A (A (A (A (A (M (qOf s u).1 (dq s b).1) (M (qOf s u).2 (dq s b).2)) (A (M (qOf s u).1 (dq s b).1) (M (qOf s u).2 (dq s b).2)))
                    (A (A (M (qOf s u).1 (dq s b).1) (M (qOf s u).2 (dq s b).2)) (A (M (qOf s u).1 (dq s b).1) (M (qOf s u).2 (dq s b).2))))
                 (N (A (dm s b) (dm s b))))
            (N (A (A (A (A (M (qOf s v).1 (dq s b).1) (M (qOf s v).2 (dq s b).2)) (A (M (qOf s v).1 (dq s b).1) (M (qOf s v).2 (dq s b).2)))
                    (A (A (M (qOf s v).1 (dq s b).1) (M (qOf s v).2 (dq s b).2)) (A (M (qOf s v).1 (dq s b).1) (M (qOf s v).2 (dq s b).2))))
                 (N (A (dm s b) (dm s b)))))))
      (M (A zeroQ (N zeroQ)) (A zeroQ (N zeroQ))))))
    apply budget e (M c16 c16) (M big big) _ _ cB kd1
    rw [dd, k1_id, r1_id, quad_id]
    have e4 : A (M F4 (M F4 (M T2 (A (M (M F16 (M (mulQ (mulQ e c16) c16) (mulQ (mulQ e c16) c16))) F8)
          (M (M F16 (M (mulQ (mulQ e c16) c16) (mulQ (mulQ e c16) c16))) F8)))))
        (N (M F4 (M (A (A (M (A (qOf s u).1 (N (qOf s v).1)) (dq s b).1) (M (A (qOf s u).2 (N (qOf s v).2)) (dq s b).2))
            (A (M (A (qOf s u).1 (N (qOf s v).1)) (dq s b).1) (M (A (qOf s u).2 (N (qOf s v).2)) (dq s b).2)))
          (A (A (M (A (qOf s u).1 (N (qOf s v).1)) (dq s b).1) (M (A (qOf s u).2 (N (qOf s v).2)) (dq s b).2))
            (A (M (A (qOf s u).1 (N (qOf s v).1)) (dq s b).1) (M (A (qOf s u).2 (N (qOf s v).2)) (dq s b).2))))))
      = M F4 (A (M F4 (M T2 (A (M (M F16 (M (mulQ (mulQ e c16) c16) (mulQ (mulQ e c16) c16))) F8)
          (M (M F16 (M (mulQ (mulQ e c16) c16) (mulQ (mulQ e c16) c16))) F8))))
        (N (M (A (A (M (A (qOf s u).1 (N (qOf s v).1)) (dq s b).1) (M (A (qOf s u).2 (N (qOf s v).2)) (dq s b).2))
            (A (M (A (qOf s u).1 (N (qOf s v).1)) (dq s b).1) (M (A (qOf s u).2 (N (qOf s v).2)) (dq s b).2)))
          (A (A (M (A (qOf s u).1 (N (qOf s v).1)) (dq s b).1) (M (A (qOf s u).2 (N (qOf s v).2)) (dq s b).2))
            (A (M (A (qOf s u).1 (N (qOf s v).1)) (dq s b).1) (M (A (qOf s u).2 (N (qOf s v).2)) (dq s b).2)))))) := fac _ _ _
    rw [e4]
    exact ratPos.nn_mul _ _ f4_nn
      (dbl_bound _ _ _ _ (prod_bound _ _ _ _ q1 (d1_le s b) h16) (prod_bound _ _ _ _ q2 (d2_le' s b) h16))
  | i + 2, h => exact (Nat.not_succ_le_self 1 (Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le i)))
      (Nat.le_of_succ_le_succ h))).elim

end OctUC5L

#print axioms OctUC5L.lo_der_close
