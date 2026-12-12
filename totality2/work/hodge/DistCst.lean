/-
  hodge/DistCst.lean — HODGE goal HC-T1c-d4a: for constant sequences, DistC reduces to one rational inequality:
      |x − y|² ≤ e², e ≥ 0   ⇒   DistC (cst x) (cst y) e.
    sq_grow, dist_cst
  Lean 4 core plus hodge/P1OctC1. Proofs by hand.
-/
import hodge.P1OctC1

namespace DistCst
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap QLe

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem sq_split (e η G : Q) : A (M (A e η) (A e η)) (N G) = A (A (M e e) (N G)) (M η (A (A e e) η)) := by
  lib_ring

/-- **Constant sequences within e.** -/
theorem dist_cst (x y : GQ) (e : Q) (he : ratPos.nn e) (h : ratPos.nn (A (M e e) (N (gnorm2 (gsub x y))))) :
    DistC (cst x) (cst y) e := fun η hη => ⟨0, fun _ _ => by
  show leQ (gnorm2 (gsub x y)) (mulQ (addQ e η) (addQ e η))
  apply le_of_nn_sub
  show ratPos.nn (A (M (A e η) (A e η)) (N (gnorm2 (gsub x y))))
  rw [sq_split]
  have hη := TriangPt0.nn_of_pos η hη
  exact ratPos.nn_add _ _ h (ratPos.nn_mul _ _ hη (ratPos.nn_add _ _ (ratPos.nn_add _ _ he he) hη))⟩

end DistCst

#print axioms DistCst.sq_split
#print axioms DistCst.dist_cst
