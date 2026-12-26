/-
  hodge/OctUC2L.lean — HODGE goal HC-T1d-2c-2 (uniform continuity of the upper lift, vertex lists of length <= 5):
  with delta = e/16 and any vertex list s of length at most 5 (as for the projected chains of hodge/ProdOct),
  CloseL u v delta => VDist (upper lift at u) (upper lift at v) e; from hodge/OctUC1L (constant 64) and the budget
  128 <= 256.
    f128_id, f128_le, up_close
  Lean 4 core plus hodge/OctUC1L, hodge/OctUC2. Proofs by hand.
-/
import hodge.OctUC1L
import hodge.OctUC2

namespace OctUC2L
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap P1OctPt P1OctBox P1OctC1 TriangPt0 SimpConv SimpUnit AffDiff
  DistCst OctUC2

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "F4" => A (A ratR.one ratR.one) (A ratR.one ratR.one)
local notation "F8" => A F4 F4
local notation "F16" => A (A F4 F4) (A F4 F4)
local notation "F64" => A (A F16 F16) (A F16 F16)

theorem f128_id : A big (N (A F64 F64)) = M F8 (M F4 F4) := by
  show A (M F4 (M F8 F8)) (N (A F64 F64)) = _
  lib_ring

/-- 128 <= 256. -/
theorem f128_le : ratPos.nn (A big (N (A F64 F64))) := by
  rw [f128_id]
  exact ratPos.nn_mul _ _ f8_nn (ratPos.nn_mul _ _ f4_nn f4_nn)

/-- **Distance clause for the upper lift, vertex lists of length at most 5.** -/
theorem up_close (s : Simp) (hs : s.length ≤ 5) (e : Q) (he : ratPos.nn e) (u v : List Q) (hl : u.length = v.length)
    (hc : CloseL u v (mulQ e c16)) :
    VDist ((upL (qOf s u) (mOf s u)).map cst) ((upL (qOf s v) (mOf s v)).map cst) e := by
  refine ⟨rfl, fun i hi => ?_⟩
  match i, hi with
  | 0, _ => exact distc_self _ e
  | 1, _ =>
    apply dist_cst _ _ e he
    show ratPos.nn (A (M e e) (N (A (M (A (qOf s u).1 (N (qOf s v).1)) (A (qOf s u).1 (N (qOf s v).1)))
      (M (A (qOf s u).2 (N (qOf s v).2)) (A (qOf s u).2 (N (qOf s v).2))))))
    apply budget e c16 big (A F64 F64) _ c16_big f128_le
    rw [two_id]
    exact ratPos.nn_add _ _ (OctUC1L.dq1_close s hs _ u v hl hc) (OctUC1L.dq2_close s hs _ u v hl hc)
  | i + 2, h => exact (Nat.not_succ_le_self 1 (Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le i)))
      (Nat.le_of_succ_le_succ h))).elim

end OctUC2L

#print axioms OctUC2L.f128_id
#print axioms OctUC2L.f128_le
#print axioms OctUC2L.up_close
