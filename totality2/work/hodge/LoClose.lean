/-
  hodge/LoClose.lean — HODGE goal HC-T1c-f2c (x) (lower/lower injectivity, from |q − q'|₁ to the points of |K|):
  if d = |q1 − q1'| + |q2 − q2'| has d² <= D² (D >= 0), then both coordinate differences are bounded by D and the
  lower point map Fv5 (hodge/KPtLo) moves by at most 4D (hodge/PpLip5.fv5_close).
    bnd_of       D − (|x| + |y|) >= 0  ⇒  Bnd D x ∧ Bnd D y
    lo_close     the statement
  Lean 4 core plus hodge/LoGlue (root_le), hodge/PpLip5. Proofs by hand.
-/
import hodge.LoGlue
import hodge.PpLip5

namespace LoClose
open Open.HodgeF LibRat Open.RQ P1OctMap LibRing QAbs LoClamp KPtLo PpLip

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem bnd_of (D x y : Q) (h : ratPos.nn (A D (N (A (absQ x) (absQ y))))) : Bnd D x ∧ Bnd D y := by
  have gx := abs_ge x
  have gy := abs_ge y
  have nx := abs_nn x
  have ny := abs_nn y
  generalize absQ x = ax at h gx nx
  generalize absQ y = ay at h gy ny
  exact ⟨⟨LoGlue.nn_eq _ (A (A (A D (N (A ax ay))) (A ax (N x))) ay) (by lib_ring)
            (ratPos.nn_add _ _ (ratPos.nn_add _ _ h gx.1) ny),
          LoGlue.nn_eq _ (A (A (A D (N (A ax ay))) (A ax x)) ay) (by lib_ring)
            (ratPos.nn_add _ _ (ratPos.nn_add _ _ h gx.2) ny)⟩,
    ⟨LoGlue.nn_eq _ (A (A (A D (N (A ax ay))) (A ay (N y))) ax) (by lib_ring)
            (ratPos.nn_add _ _ (ratPos.nn_add _ _ h gy.1) nx),
          LoGlue.nn_eq _ (A (A (A D (N (A ax ay))) (A ay y)) ax) (by lib_ring)
            (ratPos.nn_add _ _ (ratPos.nn_add _ _ h gy.2) nx)⟩⟩

/-- **|q − q'|₁ <= D moves the lower point by at most 4D.** -/
theorem lo_close (q q' : GQ) (D : Q) (hD : ratPos.nn D)
    (h : ratPos.nn (A (M D D) (N (M (A (absQ (A q.1 (N q'.1))) (absQ (A q.2 (N q'.2))))
      (A (absQ (A q.1 (N q'.1))) (absQ (A q.2 (N q'.2)))))))) :
    CloseL (Fv5 q) (Fv5 q') (A (A D D) (A D D)) := by
  have hr := LoGlue.root_le D _ hD (ratPos.nn_add _ _ (abs_nn _) (abs_nn _)) h
  obtain ⟨b1, b2⟩ := bnd_of D _ _ hr
  exact PpLip5.fv5_close q q' D hD b1 b2

end LoClose

#print axioms LoClose.bnd_of
#print axioms LoClose.lo_close
