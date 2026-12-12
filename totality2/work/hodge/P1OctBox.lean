/-
  hodge/P1OctBox.lean — HODGE goal HC-T1c-d (bounds for the C¹ clause): the vertex values of the octahedral maps
  lie in [−1, 1] (unit), so every edge difference d = dq s b, e = dm s b has e² ≤ 4 and |d|² ≤ 8 (edge_d, edge_e),
  and the two remainder coefficients of hodge/P1OctRem have squared size at most 256:
      |2e·d̄|² ≤ 256 (box_lo1),   |(2|d|², 0)|² ≤ 256 (box_lo2).
    unit, diff_sq, edge_e, edge_d, box_lo1, box_lo2
  Lean 4 core plus hodge/P1OctMap, hodge/QLe. Proofs by hand.
-/
import hodge.P1OctMap
import hodge.QLe

namespace P1OctBox
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "F4" => A (A ratR.one ratR.one) (A ratR.one ratR.one)
local notation "F8" => A F4 F4

/-- c ∈ [−1, 1]. -/
def Unit (c : Q) : Prop := ratPos.nn (A ratR.one (N c)) ∧ ratPos.nn (A ratR.one c)

/-- The vertex values are in [−1, 1]. -/
theorem unit (x : Nat) : Unit (qv x).1 ∧ Unit (qv x).2 ∧ Unit (mv x) := by
  match x with
  | 0 => exact ⟨⟨⟨0, rfl⟩, ⟨2, rfl⟩⟩, ⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩, ⟨⟨0, rfl⟩, ⟨2, rfl⟩⟩⟩
  | 1 => exact ⟨⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩, ⟨⟨0, rfl⟩, ⟨2, rfl⟩⟩, ⟨⟨0, rfl⟩, ⟨2, rfl⟩⟩⟩
  | 2 => exact ⟨⟨⟨2, rfl⟩, ⟨0, rfl⟩⟩, ⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩, ⟨⟨0, rfl⟩, ⟨2, rfl⟩⟩⟩
  | 3 => exact ⟨⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩, ⟨⟨2, rfl⟩, ⟨0, rfl⟩⟩, ⟨⟨0, rfl⟩, ⟨2, rfl⟩⟩⟩
  | _ + 4 => exact ⟨⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩, ⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩, ⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩⟩

theorem four_split (u v : Q) :
    A F4 (N (M (A u (N v)) (A u (N v))))
    = M (A (A ratR.one (N u)) (A ratR.one v)) (A (A ratR.one u) (A ratR.one (N v))) := by
  lib_ring

/-- u, v ∈ [−1, 1] ⇒ (u − v)² ≤ 4. -/
theorem diff_sq (u v : Q) (hu : Unit u) (hv : Unit v) :
    ratPos.nn (A F4 (N (M (A u (N v)) (A u (N v))))) := by
  rw [four_split]
  exact ratPos.nn_mul _ _ (ratPos.nn_add _ _ hu.1 hv.2) (ratPos.nn_add _ _ hu.2 hv.1)

theorem one_nn : ratPos.nn ratR.one := ex_one_nn
theorem f4_nn : ratPos.nn F4 := ratPos.nn_add _ _ (ratPos.nn_add _ _ one_nn one_nn) (ratPos.nn_add _ _ one_nn one_nn)
theorem f8_nn : ratPos.nn F8 := ratPos.nn_add _ _ f4_nn f4_nn

/-- e² ≤ 4 for e = dm s b. -/
theorem edge_e (s : Simp) (b : Nat) : ratPos.nn (A F4 (N (M (dm s b) (dm s b)))) :=
  diff_sq _ _ (unit (nthD s (b + 1) 0)).2.2 (unit (nthD s 0 0)).2.2

theorem eight_split (p q : Q) : A F8 (N (A p q)) = A (A F4 (N p)) (A F4 (N q)) := by
  lib_ring

/-- |d|² ≤ 8 for d = dq s b. -/
theorem edge_d (s : Simp) (b : Nat) : ratPos.nn (A F8 (N (gnorm2 (dq s b)))) := by
  show ratPos.nn (A F8 (N (A (M (dq s b).1 (dq s b).1) (M (dq s b).2 (dq s b).2))))
  rw [eight_split]
  exact ratPos.nn_add _ _ (diff_sq _ _ (unit (nthD s (b + 1) 0)).1 (unit (nthD s 0 0)).1)
    (diff_sq _ _ (unit (nthD s (b + 1) 0)).2.1 (unit (nthD s 0 0)).2.1)

/-- 256 = 4·8·8. -/
def big : Q := M F4 (M F8 F8)

theorem big_nn : ratPos.nn big := ratPos.nn_mul _ _ f4_nn (ratPos.nn_mul _ _ f8_nn f8_nn)

theorem lo1_split (e d1 d2 : Q) :
    A (M F4 (M F8 F8)) (N (A (M (M (A e e) d1) (M (A e e) d1)) (M (M (A e e) (N d2)) (M (A e e) (N d2)))))
    = A (M F8 (M F4 F4)) (M F4 (A (M (A F4 (N (M e e))) F8)
        (M (M e e) (A F8 (N (A (M d1 d1) (M d2 d2))))))) := by
  lib_ring

/-- **|2e·d̄|² ≤ 256** on every edge. -/
theorem box_lo1 (s : Simp) (b : Nat) :
    ratPos.nn (A big (N (gnorm2 (gscale (addQ (dm s b) (dm s b)) (gconj (dq s b)))))) := by
  show ratPos.nn (A (M F4 (M F8 F8)) (N (A (M (M (A (dm s b) (dm s b)) (dq s b).1) (M (A (dm s b) (dm s b)) (dq s b).1))
    (M (M (A (dm s b) (dm s b)) (N (dq s b).2)) (M (A (dm s b) (dm s b)) (N (dq s b).2))))))
  rw [lo1_split]
  exact ratPos.nn_add _ _ (ratPos.nn_mul _ _ f8_nn (ratPos.nn_mul _ _ f4_nn f4_nn))
    (ratPos.nn_mul _ _ f4_nn (ratPos.nn_add _ _ (ratPos.nn_mul _ _ (edge_e s b) f8_nn)
      (ratPos.nn_mul _ _ (ratPos.nn_sq _) (edge_d s b))))

theorem lo2_split (D : Q) :
    A (M F4 (M F8 F8)) (N (A (M (A D D) (A D D)) (M ratR.zero ratR.zero)))
    = M F4 (M (A F8 (N D)) (A (A F8 (N D)) (A D D))) := by
  lib_ring

/-- **|(2|d|², 0)|² ≤ 256** on every edge. -/
theorem box_lo2 (s : Simp) (b : Nat) :
    ratPos.nn (A big (N (gnorm2 (addQ (gnorm2 (dq s b)) (gnorm2 (dq s b)), zeroQ)))) := by
  have hD : ratPos.nn (gnorm2 (dq s b)) := ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)
  show ratPos.nn (A (M F4 (M F8 F8)) (N (A (M (A (gnorm2 (dq s b)) (gnorm2 (dq s b))) (A (gnorm2 (dq s b)) (gnorm2 (dq s b))))
    (M ratR.zero ratR.zero))))
  rw [lo2_split]
  exact ratPos.nn_mul _ _ f4_nn (ratPos.nn_mul _ _ (edge_d s b)
    (ratPos.nn_add _ _ (edge_d s b) (ratPos.nn_add _ _ hD hD)))

end P1OctBox

#print axioms P1OctBox.unit
#print axioms P1OctBox.four_split
#print axioms P1OctBox.diff_sq
#print axioms P1OctBox.edge_e
#print axioms P1OctBox.edge_d
#print axioms P1OctBox.big_nn
#print axioms P1OctBox.lo1_split
#print axioms P1OctBox.box_lo1
#print axioms P1OctBox.lo2_split
#print axioms P1OctBox.box_lo2
