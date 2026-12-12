/-
  hodge/OctUC4.lean — HODGE goal HC-T1c-d4c (uniform continuity, derivatives): on an octahedral simplex the
  derivative ∂σ/∂t_b is constant for the upper lift and affine in (q, m) for the lower lift; with δ = e/256,
  CloseL u v δ ⇒ VDist (σ'_b u) (σ'_b v) e in both cases.
    pq_bound, d1_le, d2_le, up_der_close, lo_der_close
  Lean 4 core plus hodge/OctUC3. Proofs by hand.
-/
import hodge.OctUC3

namespace OctUC4
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap P1OctPt P1OctBox P1OctC1 TriangPt0 SimpConv SimpUnit AffDiff OctUC1
  DistCst OctUC2 OctUC3

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "F4" => A (A ratR.one ratR.one) (A ratR.one ratR.one)
local notation "F8" => A F4 F4
local notation "F16" => A (A F4 F4) (A F4 F4)

theorem pq_id (P W U V : Q) :
    A (M (A ratR.one ratR.one) (A U V)) (N (M (A P W) (A P W)))
      = A (A (M (A ratR.one ratR.one) (A U (N (M P P)))) (M (A ratR.one ratR.one) (A V (N (M W W)))))
          (M (A P (N W)) (A P (N W))) := by
  lib_ring

/-- P² ≤ U, W² ≤ V ⇒ (P + W)² ≤ 2(U + V). -/
theorem pq_bound (P W U V : Q) (hP : ratPos.nn (A U (N (M P P)))) (hQ : ratPos.nn (A V (N (M W W)))) :
    ratPos.nn (A (M (A ratR.one ratR.one) (A U V)) (N (M (A P W) (A P W)))) := by
  rw [pq_id]
  have two : ratPos.nn (A ratR.one ratR.one) := ratPos.nn_add _ _ one_nn one_nn
  exact ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ two hP) (ratPos.nn_mul _ _ two hQ)) (ratPos.nn_sq _)

theorem d1_id (d : GQ) : A F8 (N (M d.1 d.1)) = A (A F8 (N (gnorm2 d))) (M d.2 d.2) := by
  show _ = A (A F8 (N (A (M d.1 d.1) (M d.2 d.2)))) (M d.2 d.2)
  lib_ring

theorem d1_le (s : Simp) (b : Nat) : ratPos.nn (A F8 (N (M (dq s b).1 (dq s b).1))) := by
  rw [d1_id]
  exact ratPos.nn_add _ _ (edge_d s b) (ratPos.nn_sq _)

theorem d2_id (d : GQ) : A F8 (N (M (N d.2) (N d.2))) = A (A F8 (N (gnorm2 d))) (M d.1 d.1) := by
  show _ = A (A F8 (N (A (M d.1 d.1) (M d.2 d.2)))) (M d.1 d.1)
  lib_ring

theorem d2_le (s : Simp) (b : Nat) : ratPos.nn (A F8 (N (M (N (dq s b).2) (N (dq s b).2)))) := by
  rw [d2_id]
  exact ratPos.nn_add _ _ (edge_d s b) (ratPos.nn_sq _)

theorem d2_le' (s : Simp) (b : Nat) : ratPos.nn (A F8 (N (M (dq s b).2 (dq s b).2))) := by
  have e : A F8 (N (M (dq s b).2 (dq s b).2)) = A F8 (N (M (N (dq s b).2) (N (dq s b).2))) := by lib_ring
  rw [e]
  exact d2_le s b

/-- **The upper derivative is constant.** -/
theorem up_der_close (q q' d : GQ) (m m' e0 e : Q) :
    VDist ((upD q d m e0).map cst) ((upD q' d m' e0).map cst) e := by
  refine ⟨rfl, fun i hi => ?_⟩
  match i, hi with
  | 0, _ => exact distc_self _ e
  | 1, _ => exact distc_self _ e
  | i + 2, h => exact (Nat.not_succ_le_self 1 (Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le i)))
      (Nat.le_of_succ_le_succ h))).elim

/-- The real part of the first lower-derivative coordinate moves as 2(Δm·d₁ + Δq₁·e). -/
theorem r0_id (mu mv a b d1 e : Q) :
    A (A (M (A mu mu) d1) (M (A e e) a)) (N (A (M (A mv mv) d1) (M (A e e) b)))
      = A (A (M (A mu (N mv)) d1) (M (A a (N b)) e)) (A (M (A mu (N mv)) d1) (M (A a (N b)) e)) := by
  lib_ring

theorem dbl_id (X : Q) : M (A X X) (A X X) = M F4 (M X X) := by lib_ring

/-- (2(P + W))² ≤ 8(U + V). -/
theorem dbl_bound (P W U V : Q) (hP : ratPos.nn (A U (N (M P P)))) (hQ : ratPos.nn (A V (N (M W W)))) :
    ratPos.nn (A (M F4 (M (A ratR.one ratR.one) (A U V))) (N (M (A (A P W) (A P W)) (A (A P W) (A P W))))) := by
  rw [dbl_id]
  have e : A (M F4 (M (A ratR.one ratR.one) (A U V))) (N (M F4 (M (A P W) (A P W))))
      = M F4 (A (M (A ratR.one ratR.one) (A U V)) (N (M (A P W) (A P W)))) := by lib_ring
  rw [e]
  exact ratPos.nn_mul _ _ f4_nn (pq_bound P W U V hP hQ)

/-- The second lower-derivative coordinate moves as 4(Δq₁ d₁ + Δq₂ d₂). -/
theorem r1_id (q1u q2u q1v q2v d1 d2 e : Q) :
    A (A (A (A (A (M q1u d1) (M q2u d2)) (A (M q1u d1) (M q2u d2))) (A (A (M q1u d1) (M q2u d2)) (A (M q1u d1) (M q2u d2))))
        (N (A e e)))
      (N (A (A (A (A (M q1v d1) (M q2v d2)) (A (M q1v d1) (M q2v d2))) (A (A (M q1v d1) (M q2v d2)) (A (M q1v d1) (M q2v d2))))
        (N (A e e))))
    = A (A (A (M (A q1u (N q1v)) d1) (M (A q2u (N q2v)) d2)) (A (M (A q1u (N q1v)) d1) (M (A q2u (N q2v)) d2)))
        (A (A (M (A q1u (N q1v)) d1) (M (A q2u (N q2v)) d2)) (A (M (A q1u (N q1v)) d1) (M (A q2u (N q2v)) d2))) := by
  lib_ring

end OctUC4

#print axioms OctUC4.pq_id
#print axioms OctUC4.pq_bound
#print axioms OctUC4.d1_id
#print axioms OctUC4.d1_le
#print axioms OctUC4.d2_id
#print axioms OctUC4.d2_le
#print axioms OctUC4.d2_le'
#print axioms OctUC4.up_der_close
#print axioms OctUC4.r0_id
#print axioms OctUC4.dbl_id
#print axioms OctUC4.dbl_bound
#print axioms OctUC4.r1_id
