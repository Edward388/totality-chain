/-
  hodge/OctUC3L.lean — HODGE goal HC-T1d-2c-3 (uniform continuity of the lower lift, vertex lists of length <= 5):
  the bounds of hodge/OctUC1L at half the step give back the constant 16 of hodge/OctUC1 (64 (delta/2)^2 = 16 delta^2),
  so the distance clause of hodge/OctUC3 holds for any vertex list of length at most 5 with delta = e/512.
    quad_half, dq1_h, dq2_h, dm_h, lo_close
  Lean 4 core plus hodge/OctUC2L, hodge/OctUC3, hodge/CoefClose. Proofs by hand.
-/
import hodge.OctUC2L
import hodge.OctUC3
import hodge.CoefClose

namespace OctUC3L
open Open.HodgeF LibRat Open.RQ LibRing P1Oct P1OctMap P1OctPt P1OctBox P1OctC1 TriangPt0 SimpConv SimpUnit AffDiff
  DistCst OctUC2 OctUC3

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "F4" => A (A ratR.one ratR.one) (A ratR.one ratR.one)
local notation "F8" => A F4 F4
local notation "F16" => A (A F4 F4) (A F4 F4)
local notation "F64" => A (A F16 F16) (A F16 F16)

theorem quad_id (x : Q) : M F64 (M x x) = M F16 (M (A x x) (A x x)) := by lib_ring

/-- 64 (delta/2)^2 = 16 delta^2. -/
theorem quad_half (δ : Q) : M F64 (M (M Bisect.c2 δ) (M Bisect.c2 δ)) = M F16 (M δ δ) := by
  rw [quad_id]
  have h : A (M Bisect.c2 δ) (M Bisect.c2 δ) = δ := CoefClose.half_sum δ
  rw [h]

theorem dq1_h (s : Simp) (hs : s.length ≤ 5) (δ : Q) (u v : List Q) (hl : u.length = v.length)
    (hc : CloseL u v (M Bisect.c2 δ)) :
    ratPos.nn (A (M F16 (M δ δ)) (N (M (A (qOf s u).1 (N (qOf s v).1)) (A (qOf s u).1 (N (qOf s v).1))))) := by
  rw [← quad_half δ]
  exact OctUC1L.dq1_close s hs _ u v hl hc

theorem dq2_h (s : Simp) (hs : s.length ≤ 5) (δ : Q) (u v : List Q) (hl : u.length = v.length)
    (hc : CloseL u v (M Bisect.c2 δ)) :
    ratPos.nn (A (M F16 (M δ δ)) (N (M (A (qOf s u).2 (N (qOf s v).2)) (A (qOf s u).2 (N (qOf s v).2))))) := by
  rw [← quad_half δ]
  exact OctUC1L.dq2_close s hs _ u v hl hc

theorem dm_h (s : Simp) (hs : s.length ≤ 5) (δ : Q) (u v : List Q) (hl : u.length = v.length)
    (hc : CloseL u v (M Bisect.c2 δ)) :
    ratPos.nn (A (M F16 (M δ δ)) (N (M (A (mOf s u) (N (mOf s v))) (A (mOf s u) (N (mOf s v)))))) := by
  rw [← quad_half δ]
  exact OctUC1L.dm_close s hs _ u v hl hc

/-- **Distance clause for the lower lift, vertex lists of length at most 5** (half the step of hodge/OctUC3). -/
theorem lo_close (s : Simp) (hs : s.length ≤ 5) (e : Q) (he : ratPos.nn e) (u v : List Q) (d : Nat)
    (hu : InSimplex d u) (hv : InSimplex d v) (hc : CloseL u v (M Bisect.c2 (mulQ (mulQ e c16) c16))) :
    VDist ((loL (qOf s u) (mOf s u)).map cst) ((loL (qOf s v) (mOf s v)).map cst) e := by
  have hl : u.length = v.length := hu.1.trans hv.1.symm
  have q1 := dq1_h s hs _ u v hl hc
  have q2 := dq2_h s hs _ u v hl hc
  have m0 := dm_h s hs _ u v hl hc
  refine ⟨rfl, fun i hi => ?_⟩
  match i, hi with
  | 0, _ =>
    apply dist_cst _ _ e he
    show ratPos.nn (A (M e e) (N (A
      (M (A (M (A (mOf s u) (mOf s u)) (qOf s u).1) (N (M (A (mOf s v) (mOf s v)) (qOf s v).1)))
         (A (M (A (mOf s u) (mOf s u)) (qOf s u).1) (N (M (A (mOf s v) (mOf s v)) (qOf s v).1))))
      (M (A (M (A (mOf s u) (mOf s u)) (N (qOf s u).2)) (N (M (A (mOf s v) (mOf s v)) (N (qOf s v).2))))
         (A (M (A (mOf s u) (mOf s u)) (N (qOf s u).2)) (N (M (A (mOf s v) (mOf s v)) (N (qOf s v).2))))))))
    apply budget e (M c16 c16) (M big big) (A big big) _ cB kb0
    rw [dd, two_id]
    have q2' : ratPos.nn (A (M F16 (M (mulQ (mulQ e c16) c16) (mulQ (mulQ e c16) c16)))
        (N (M (A (N (qOf s u).2) (N (N (qOf s v).2))) (A (N (qOf s u).2) (N (N (qOf s v).2)))))) := by
      rw [neg_diff]; exact q2
    exact ratPos.nn_add _ _
      (c0_bound _ _ _ _ _ m0 q1 (q1_unit s u d hu) (m_unit s v d hv))
      (c0_bound _ _ _ _ _ m0 q2' (unit_neg _ (q2_unit s u d hu)) (m_unit s v d hv))
  | 1, _ =>
    apply dist_cst _ _ e he
    show ratPos.nn (A (M e e) (N (A
      (M (A (sc (qOf s u).1 (qOf s u).2 (mOf s u)) (N (sc (qOf s v).1 (qOf s v).2 (mOf s v))))
         (A (sc (qOf s u).1 (qOf s u).2 (mOf s u)) (N (sc (qOf s v).1 (qOf s v).2 (mOf s v)))))
      (M (A zeroQ (N zeroQ)) (A zeroQ (N zeroQ))))))
    apply budget e (M c16 c16) (M big big) _ _ cB kb1
    rw [dd, zero_drop]
    exact c1_bound _ _ _ _ _ _ _ q1 q2 m0 (q1_unit s u d hu) (q2_unit s u d hu) (q1_unit s v d hv) (q2_unit s v d hv)
  | i + 2, h => exact (Nat.not_succ_le_self 1 (Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le i)))
      (Nat.le_of_succ_le_succ h))).elim

end OctUC3L

#print axioms OctUC3L.quad_id
#print axioms OctUC3L.quad_half
#print axioms OctUC3L.dq1_h
#print axioms OctUC3L.dq2_h
#print axioms OctUC3L.dm_h
#print axioms OctUC3L.lo_close
