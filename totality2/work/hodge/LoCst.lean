/-
  hodge/LoCst.lean — HODGE goal HC-T1c-e5 (the constant c of a unit direction): for d with |d|² = 1 the number
  c = |d₁| + |d₂| satisfies c ≥ 0, c² ≥ 1 and c² ≤ 2 (the hypotheses hc, hc2 of hodge/LoFill and, through c ≥ 1,
  of hodge/LoEnd), so the starting bracket [0, 1/c] has width at most 1 and the depth constant does not depend on d.
    c_nn, c_ge, c_le2
  Lean 4 core plus hodge/QAbs, hodge/LoWedge. Proofs by hand.
-/
import hodge.QAbs
import hodge.LoWedge

namespace LoCst
open Open.HodgeF LibRat Open.RQ P1OctBox QAbs LoWedge LibRing

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "T2" => A ratR.one ratR.one

theorem c_nn (d : GQ) : ratPos.nn (A (absQ d.1) (absQ d.2)) :=
  ratPos.nn_add _ _ (abs_nn _) (abs_nn _)

/-- **c² ≥ 1.** -/
theorem c_ge (d : GQ) (hd : nd d = ratR.one) :
    ratPos.nn (A (M (A (absQ d.1) (absQ d.2)) (A (absQ d.1) (absQ d.2))) (N ratR.one)) := by
  rw [← hd]
  show ratPos.nn (A (M (A (absQ d.1) (absQ d.2)) (A (absQ d.1) (absQ d.2))) (N (A (M d.1 d.1) (M d.2 d.2))))
  have ha : M (absQ d.1) (absQ d.1) = M d.1 d.1 := abs_sq d.1
  have hb : M (absQ d.2) (absQ d.2) = M d.2 d.2 := abs_sq d.2
  rw [← ha, ← hb]
  have hx := abs_nn d.1
  have hy := abs_nn d.2
  generalize absQ d.1 = x at hx ⊢
  generalize absQ d.2 = y at hy ⊢
  have e : A (M (A x y) (A x y)) (N (A (M x x) (M y y))) = M T2 (M x y) := by lib_ring
  rw [e]
  exact ratPos.nn_mul _ _ (ratPos.nn_add _ _ one_nn one_nn) (ratPos.nn_mul _ _ hx hy)

/-- **c² ≤ 2.** -/
theorem c_le2 (d : GQ) (hd : nd d = ratR.one) :
    ratPos.nn (A T2 (N (M (A (absQ d.1) (absQ d.2)) (A (absQ d.1) (absQ d.2))))) := by
  rw [← hd]
  show ratPos.nn (A (A (A (M d.1 d.1) (M d.2 d.2)) (A (M d.1 d.1) (M d.2 d.2)))
    (N (M (A (absQ d.1) (absQ d.2)) (A (absQ d.1) (absQ d.2)))))
  have ha : M (absQ d.1) (absQ d.1) = M d.1 d.1 := abs_sq d.1
  have hb : M (absQ d.2) (absQ d.2) = M d.2 d.2 := abs_sq d.2
  rw [← ha, ← hb]
  generalize absQ d.1 = x
  generalize absQ d.2 = y
  have e : A (A (A (M x x) (M y y)) (A (M x x) (M y y))) (N (M (A x y) (A x y)))
      = M (A x (N y)) (A x (N y)) := by lib_ring
  rw [e]
  exact ratPos.nn_sq _

end LoCst

#print axioms LoCst.c_nn
#print axioms LoCst.c_ge
#print axioms LoCst.c_le2
