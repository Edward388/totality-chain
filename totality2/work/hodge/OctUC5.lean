/-
  hodge/OctUC5.lean — HODGE goal HC-T1c-d4c (uniform continuity, lower derivative): with δ = e/256 on an
  octahedral simplex, CloseL u v δ ⇒ VDist (σ'_b u) (σ'_b v) e for the lower lift, whose derivative
  (2m d̄ + 2e q̄, 4 Re(q̄ d) − 2e) is affine in (q, m); the bounds are 3072 δ² and 8192 δ², below 65536 δ² = e².
    kd0, kd1, lo_der_close
  Lean 4 core plus hodge/OctUC4. Proofs by hand.
-/
import hodge.OctUC4

namespace OctUC5
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap P1OctPt P1OctBox P1OctC1 TriangPt0 SimpConv SimpUnit AffDiff OctUC1
  DistCst OctUC2 OctUC3 OctUC4

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "F4" => A (A ratR.one ratR.one) (A ratR.one ratR.one)
local notation "F8" => A F4 F4
local notation "F16" => A (A F4 F4) (A F4 F4)
local notation "T2" => A ratR.one ratR.one

theorem kd0_gen (b u : Q) :
    A (M b b) (N (A (M u (M T2 (A (M (A (A u u) (A u u)) (A u u)) (M (A (A u u) (A u u)) u)))) (M u (M T2 (A (M (A (A u u) (A u u)) (A u u)) (M (A (A u u) (A u u)) u))))))
      = A (M b (A b (N (A (A u u) (A u u))))) (M (A (A u u) (A u u)) (A b (N (M (A (A u u) u) (A (A u u) (A u u)))))) := by
  lib_ring

theorem kd1_gen (b u : Q) :
    A (M b b) (N (M u (M u (M T2 (A (M (A (A u u) (A u u)) (A u u)) (M (A (A u u) (A u u)) (A u u))))))) = A (M b (A b (N (M T2 (M u (M u u)))))) (M (M T2 (M u (M u u))) (A b (N (A (A (A (A u u) (A u u)) (A (A u u) (A u u))) (A (A (A u u) (A u u)) (A (A u u) (A u u))))))) := by
  lib_ring

set_option maxRecDepth 20000 in
theorem k240 : ratPos.nn (A q256 (N F16)) := ⟨_, rfl⟩

set_option maxRecDepth 20000 in
theorem k64 : ratPos.nn (A q256 (N (M (A (A F4 F4) F4) F16))) := ⟨_, rfl⟩

set_option maxRecDepth 20000 in
theorem k128 : ratPos.nn (A q256 (N (M T2 (M F4 (M F4 F4))))) := ⟨_, rfl⟩

set_option maxRecDepth 20000 in
theorem k192 : ratPos.nn (A q256 (N (A (A F16 F16) (A F16 F16)))) := ⟨_, rfl⟩

theorem t2_nn : ratPos.nn T2 := ratPos.nn_add _ _ one_nn one_nn

theorem kd0 : ratPos.nn (A (M big big) (N (A (M F4 (M T2 (A (M F16 F8) (M F16 F4))))
    (M F4 (M T2 (A (M F16 F8) (M F16 F4))))))) := by
  rw [kd0_gen big F4]
  refine ratPos.nn_add _ _ (ratPos.nn_mul _ _ big_nn ?_) (ratPos.nn_mul _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ f4_nn f4_nn) (ratPos.nn_add _ _ f4_nn f4_nn)) ?_)
  · rw [bigv]
    exact k240
  · rw [bigv]
    exact k64

theorem kd1 : ratPos.nn (A (M big big) (N (M F4 (M F4 (M T2 (A (M F16 F8) (M F16 F8))))))) := by
  rw [kd1_gen big F4]
  refine ratPos.nn_add _ _ (ratPos.nn_mul _ _ big_nn ?_)
    (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ t2_nn (ratPos.nn_mul _ _ f4_nn (ratPos.nn_mul _ _ f4_nn f4_nn))) ?_)
  · rw [bigv]
    exact k128
  · rw [bigv]
    exact k192

theorem k0_id (δ X Y : Q) :
    A (M (A (M F4 (M T2 (A (M F16 F8) (M F16 F4)))) (M F4 (M T2 (A (M F16 F8) (M F16 F4))))) (M δ δ)) (N (A X Y))
      = A (A (M F4 (M T2 (A (M (M F16 (M δ δ)) F8) (M (M F16 (M δ δ)) F4)))) (N X)) (A (M F4 (M T2 (A (M (M F16 (M δ δ)) F8) (M (M F16 (M δ δ)) F4)))) (N Y)) := by
  lib_ring

theorem k1_gen (u δ X z : Q) :
    A (M (M u (M u (M T2 (A (M (A (A u u) (A u u)) (A u u)) (M (A (A u u) (A u u)) (A u u)))))) (M δ δ)) (N (A X (M (A z (N z)) (A z (N z)))))
      = A (M u (M u (M T2 (A (M (M (A (A u u) (A u u)) (M δ δ)) (A u u)) (M (M (A (A u u) (A u u)) (M δ δ)) (A u u)))))) (N X) := by
  lib_ring

theorem k1_id (δ X : Q) :
    A (M (M F4 (M F4 (M T2 (A (M F16 F8) (M F16 F8))))) (M δ δ)) (N (A X (M (A zeroQ (N zeroQ)) (A zeroQ (N zeroQ)))))
      = A (M F4 (M F4 (M T2 (A (M (M F16 (M δ δ)) F8) (M (M F16 (M δ δ)) F8))))) (N X) :=
  k1_gen F4 δ X zeroQ

theorem fac (u X Y : Q) : A (M u X) (N (M u Y)) = M u (A X (N Y)) := by lib_ring

theorem quad_id (S : Q) : M (A (A S S) (A S S)) (A (A S S) (A S S)) = M F4 (M (A S S) (A S S)) := by lib_ring

/-- **Distance clause for the lower derivative.** -/
theorem lo_der_close (s : Simp) (hs : s ∈ octK) (b : Nat) (e : Q) (he : ratPos.nn e) (u v : List Q) (d : Nat)
    (hu : InSimplex d u) (hv : InSimplex d v) (hc : CloseL u v (mulQ (mulQ e c16) c16)) :
    VDist ((loD (qOf s u) (dq s b) (mOf s u) (dm s b)).map cst) ((loD (qOf s v) (dq s b) (mOf s v) (dm s b)).map cst) e := by
  have hl : u.length = v.length := hu.1.trans hv.1.symm
  have q1 := dq1_close s hs _ u v hl hc
  have q2 := dq2_close s hs _ u v hl hc
  have m0 := dm_close s hs _ u v hl hc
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

end OctUC5

#print axioms OctUC5.kd0_gen
#print axioms OctUC5.kd1_gen
#print axioms OctUC5.k240
#print axioms OctUC5.k64
#print axioms OctUC5.k128
#print axioms OctUC5.k192
#print axioms OctUC5.t2_nn
#print axioms OctUC5.kd0
#print axioms OctUC5.kd1
#print axioms OctUC5.k0_id
#print axioms OctUC5.k1_gen
#print axioms OctUC5.k1_id
#print axioms OctUC5.fac
#print axioms OctUC5.quad_id
#print axioms OctUC5.lo_der_close
