/-
  hodge/OctUC3.lean — HODGE goal HC-T1c-d4c (uniform continuity, lower lift): with δ = e/256 on an octahedral
  simplex, CloseL u v δ ⇒ VDist (σ u) (σ v) e for the lower lift (2m q̄, 2|q|² + 2 − 2m). The first coordinate moves
  by at most 512 δ² in squared size, the second by at most 1728 δ², both below 65536 δ² = e².
    unit_sq, sum_sq4, prod_bound, c0_bound, c1_bound, k_le, lo_close
  Lean 4 core plus hodge/OctUC2. Proofs by hand.
-/
import hodge.OctUC2

namespace OctUC3
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap P1OctPt P1OctBox P1OctC1 TriangPt0 SimpConv SimpUnit AffDiff OctUC1
  DistCst OctUC2

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "F4" => A (A ratR.one ratR.one) (A ratR.one ratR.one)
local notation "F8" => A F4 F4
local notation "F16" => A (A F4 F4) (A F4 F4)

theorem unit_sq_id (a : Q) : A ratR.one (N (M a a)) = M (A ratR.one (N a)) (A ratR.one a) := by lib_ring

/-- a ∈ [−1, 1] ⇒ a² ≤ 1. -/
theorem unit_sq (a : Q) (h : Unit a) : ratPos.nn (A ratR.one (N (M a a))) := by
  rw [unit_sq_id]
  exact ratPos.nn_mul _ _ h.1 h.2

theorem sum_id (u v : Q) : A F4 (N (M (A u v) (A u v))) = M (A (A ratR.one (N u)) (A ratR.one (N v))) (A (A ratR.one u) (A ratR.one v)) := by
  lib_ring

/-- u, v ∈ [−1, 1] ⇒ (u + v)² ≤ 4. -/
theorem sum_sq4 (u v : Q) (hu : Unit u) (hv : Unit v) : ratPos.nn (A F4 (N (M (A u v) (A u v)))) := by
  rw [sum_id]
  exact ratPos.nn_mul _ _ (ratPos.nn_add _ _ hu.1 hv.1) (ratPos.nn_add _ _ hu.2 hv.2)

theorem prod_id (D a : Q) : M (M D a) (M D a) = M (M D D) (M a a) := by lib_ring

/-- D² ≤ X', a² ≤ Y' ⇒ (D a)² ≤ X' Y'. -/
theorem prod_bound (D a X' Y' : Q) (hX : ratPos.nn (A X' (N (M D D)))) (hY : ratPos.nn (A Y' (N (M a a))))
    (hX' : ratPos.nn X') : ratPos.nn (A (M X' Y') (N (M (M D a) (M D a)))) := by
  rw [prod_id]
  exact mono_mul _ _ _ _ hX (ratPos.nn_sq a) hY hX'

theorem mul_one' (x : Q) : M x ratR.one = x := by lib_ring

theorem c0_id (mu mv au av d : Q) :
    A (M big d) (N (M (A (M (A mu mu) au) (N (M (A mv mv) av))) (A (M (A mu mu) au) (N (M (A mv mv) av)))))
      = A (M F8 (A (A (M F16 d) (N (M (M (A mu (N mv)) au) (M (A mu (N mv)) au))))
          (A (M F16 d) (N (M (M (A au (N av)) mv) (M (A au (N av)) mv))))))
        (M F4 (M (A (M (A mu (N mv)) au) (N (M (A au (N av)) mv))) (A (M (A mu (N mv)) au) (N (M (A au (N av)) mv))))) := by
  show A (M (M F4 (M F8 F8)) d) _ = _
  lib_ring

/-- **(2 m_u a_u − 2 m_v a_v)² ≤ 256 δ².** -/
theorem c0_bound (mu mv au av δ : Q) (hm : ratPos.nn (A (M F16 (M δ δ)) (N (M (A mu (N mv)) (A mu (N mv))))))
    (ha : ratPos.nn (A (M F16 (M δ δ)) (N (M (A au (N av)) (A au (N av)))))) (hau : Unit au) (hmv : Unit mv) :
    ratPos.nn (A (M big (M δ δ))
      (N (M (A (M (A mu mu) au) (N (M (A mv mv) av))) (A (M (A mu mu) au) (N (M (A mv mv) av)))))) := by
  rw [c0_id]
  have h16 : ratPos.nn (M F16 (M δ δ)) := ratPos.nn_mul _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ f4_nn f4_nn)
    (ratPos.nn_add _ _ f4_nn f4_nn)) (ratPos.nn_sq δ)
  have p1 := prod_bound _ _ _ _ hm (unit_sq au hau) h16
  have p2 := prod_bound _ _ _ _ ha (unit_sq mv hmv) h16
  rw [mul_one'] at p1 p2
  exact ratPos.nn_add _ _ (ratPos.nn_mul _ _ f8_nn (ratPos.nn_add _ _ p1 p2)) (ratPos.nn_mul _ _ f4_nn (ratPos.nn_sq _))

theorem neg_diff (a b : Q) : M (A (N a) (N (N b))) (A (N a) (N (N b))) = M (A a (N b)) (A a (N b)) := by lib_ring

theorem unit_neg (a : Q) (h : Unit a) : Unit (N a) := by
  refine ⟨?_, ?_⟩
  · have e : A ratR.one (N (N a)) = A ratR.one a := by lib_ring
    rw [e]; exact h.2
  · exact h.1

/-- The second coordinate of the lower lift, 2|q|² + 2 − 2m. -/
def sc (p1 p2 m : Q) : Q := A (A (A (A (M p1 p1) (M p2 p2)) (A (M p1 p1) (M p2 p2))) (A ratR.one ratR.one)) (N (A m m))

theorem c1_id (p1 p2 r1 r2 mu mv d : Q) :
    A (M (M F4 (M (A (A ratR.one ratR.one) ratR.one) (A (A (M F16 F4) (M F16 F4)) F16))) d)
      (N (M (A (sc p1 p2 mu) (N (sc r1 r2 mv))) (A (sc p1 p2 mu) (N (sc r1 r2 mv)))))
    = A (M F4 (M (A (A ratR.one ratR.one) ratR.one)
          (A (A (A (M (M F16 d) F4) (N (M (M (A p1 (N r1)) (A p1 r1)) (M (A p1 (N r1)) (A p1 r1)))))
                (A (M (M F16 d) F4) (N (M (M (A p2 (N r2)) (A p2 r2)) (M (A p2 (N r2)) (A p2 r2))))))
            (A (M F16 d) (N (M (A mu (N mv)) (A mu (N mv))))))))
        (M F4 (A (A (M (A (M (A p1 (N r1)) (A p1 r1)) (N (M (A p2 (N r2)) (A p2 r2))))
                       (A (M (A p1 (N r1)) (A p1 r1)) (N (M (A p2 (N r2)) (A p2 r2)))))
                    (M (A (M (A p1 (N r1)) (A p1 r1)) (A mu (N mv))) (A (M (A p1 (N r1)) (A p1 r1)) (A mu (N mv)))))
                 (M (A (M (A p2 (N r2)) (A p2 r2)) (A mu (N mv))) (A (M (A p2 (N r2)) (A p2 r2)) (A mu (N mv)))))) := by
  unfold sc
  lib_ring

/-- **(Δ(2|q|² + 2 − 2m))² ≤ 1728 δ².** -/
theorem c1_bound (p1 p2 r1 r2 mu mv δ : Q)
    (h1 : ratPos.nn (A (M F16 (M δ δ)) (N (M (A p1 (N r1)) (A p1 (N r1))))))
    (h2 : ratPos.nn (A (M F16 (M δ δ)) (N (M (A p2 (N r2)) (A p2 (N r2))))))
    (hm : ratPos.nn (A (M F16 (M δ δ)) (N (M (A mu (N mv)) (A mu (N mv))))))
    (u1 : Unit p1) (u2 : Unit p2) (v1 : Unit r1) (v2 : Unit r2) :
    ratPos.nn (A (M (M F4 (M (A (A ratR.one ratR.one) ratR.one) (A (A (M F16 F4) (M F16 F4)) F16))) (M δ δ))
      (N (M (A (sc p1 p2 mu) (N (sc r1 r2 mv))) (A (sc p1 p2 mu) (N (sc r1 r2 mv)))))) := by
  rw [c1_id]
  have h16 : ratPos.nn (M F16 (M δ δ)) := ratPos.nn_mul _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ f4_nn f4_nn)
    (ratPos.nn_add _ _ f4_nn f4_nn)) (ratPos.nn_sq δ)
  have a1 := prod_bound _ _ _ _ h1 (sum_sq4 p1 r1 u1 v1) h16
  have a2 := prod_bound _ _ _ _ h2 (sum_sq4 p2 r2 u2 v2) h16
  exact ratPos.nn_add _ _
    (ratPos.nn_mul _ _ f4_nn (ratPos.nn_mul _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ one_nn one_nn) one_nn)
      (ratPos.nn_add _ _ (ratPos.nn_add _ _ a1 a2) hm)))
    (ratPos.nn_mul _ _ f4_nn (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)) (ratPos.nn_sq _)))

/-- The bound constants: c = 1/256 with c² · 256² = 1, and 512, 1728 ≤ 256². -/
theorem cB_id (c b : Q) : M (M (M c c) (M c c)) (M b b) = M (M (M c c) b) (M (M c c) b) := by lib_ring

theorem cB : M (M (M c16 c16) (M c16 c16)) (M big big) = ratR.one :=
  (cB_id c16 big).trans ((congrArg (fun x => M x x) c16_big).trans (mul_one' ratR.one))

theorem kb0_id (b : Q) : A (M b b) (N (A b b)) = M b (A b (N (A ratR.one ratR.one))) := by lib_ring

set_option maxRecDepth 20000 in
theorem k254 : ratPos.nn (A q256 (N (A ratR.one ratR.one))) := ⟨_, rfl⟩

theorem kb0 : ratPos.nn (A (M big big) (N (A big big))) := by
  rw [kb0_id]
  refine ratPos.nn_mul _ _ big_nn ?_
  rw [bigv]
  exact k254

theorem kb1_gen (b u : Q) :
    A (M b b) (N (M u (M (A (A ratR.one ratR.one) ratR.one)
      (A (A (M (A (A u u) (A u u)) u) (M (A (A u u) (A u u)) u)) (A (A u u) (A u u))))))
    = A (M b (A b (N (A u u))))
        (M (A u u) (A b (N (M (A (A ratR.one ratR.one) ratR.one) (A (M (A (A u u) (A u u)) u) (A u u)))))) := by
  lib_ring

theorem kb1_id (b : Q) : A (M b b) (N (M F4 (M (A (A ratR.one ratR.one) ratR.one) (A (A (M F16 F4) (M F16 F4)) F16))))
    = A (M b (A b (N F8))) (M F8 (A b (N (M (A (A ratR.one ratR.one) ratR.one) (A (M F16 F4) F8))))) :=
  kb1_gen b F4

set_option maxRecDepth 20000 in
theorem k248 : ratPos.nn (A q256 (N F8)) := ⟨_, rfl⟩

set_option maxRecDepth 20000 in
theorem k40 : ratPos.nn (A q256 (N (M (A (A ratR.one ratR.one) ratR.one) (A (M F16 F4) F8)))) := ⟨_, rfl⟩

theorem kb1 : ratPos.nn (A (M big big) (N (M F4 (M (A (A ratR.one ratR.one) ratR.one) (A (A (M F16 F4) (M F16 F4)) F16))))) := by
  rw [kb1_id]
  refine ratPos.nn_add _ _ (ratPos.nn_mul _ _ big_nn ?_) (ratPos.nn_mul _ _ f8_nn ?_)
  · rw [bigv]
    exact k248
  · rw [bigv]
    exact k40

theorem dd (e : Q) : M (M e (M c16 c16)) (M e (M c16 c16)) = M (mulQ (mulQ e c16) c16) (mulQ (mulQ e c16) c16) := by
  show _ = M (M (M e c16) c16) (M (M e c16) c16)
  lib_ring

theorem zero_drop (K d X : Q) :
    A (M K d) (N (A X (M (A zeroQ (N zeroQ)) (A zeroQ (N zeroQ))))) = A (M K d) (N X) := by
  show A (M K d) (N (A X (M (A ratR.zero (N ratR.zero)) (A ratR.zero (N ratR.zero))))) = _
  lib_ring

/-- **Distance clause for the lower lift.** -/
theorem lo_close (s : Simp) (hs : s ∈ octK) (e : Q) (he : ratPos.nn e) (u v : List Q) (d : Nat)
    (hu : InSimplex d u) (hv : InSimplex d v) (hc : CloseL u v (mulQ (mulQ e c16) c16)) :
    VDist ((loL (qOf s u) (mOf s u)).map cst) ((loL (qOf s v) (mOf s v)).map cst) e := by
  have hl : u.length = v.length := hu.1.trans hv.1.symm
  have q1 := dq1_close s hs _ u v hl hc
  have q2 := dq2_close s hs _ u v hl hc
  have m0 := dm_close s hs _ u v hl hc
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

end OctUC3

#print axioms OctUC3.unit_sq_id
#print axioms OctUC3.unit_sq
#print axioms OctUC3.sum_id
#print axioms OctUC3.sum_sq4
#print axioms OctUC3.prod_id
#print axioms OctUC3.prod_bound
#print axioms OctUC3.mul_one'
#print axioms OctUC3.c0_id
#print axioms OctUC3.c0_bound
#print axioms OctUC3.neg_diff
#print axioms OctUC3.unit_neg
#print axioms OctUC3.c1_id
#print axioms OctUC3.c1_bound
#print axioms OctUC3.cB_id
#print axioms OctUC3.cB
#print axioms OctUC3.kb0_id
#print axioms OctUC3.k254
#print axioms OctUC3.kb1_gen
#print axioms OctUC3.kb1_id
#print axioms OctUC3.k248
#print axioms OctUC3.k40
#print axioms OctUC3.kb0
#print axioms OctUC3.kb1
#print axioms OctUC3.dd
#print axioms OctUC3.zero_drop
#print axioms OctUC3.lo_close
