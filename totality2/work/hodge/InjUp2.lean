/-
  hodge/InjUp2.lean — HODGE goal HC-T1c-f1 (uniform injectivity, upper faces, second piece): on the upper faces
  the chart value q lies in the diamond |q₁| + |q₂| <= 1, so |q|^2 <= 1, and the bound of hodge/InjUp1.up_close
  becomes |q' − q|^2 <= 2 f^2.
    sq_le_one     |q₁| + |q₂| <= 1  ⇒  |q|^2 <= 1
    up_close2     the statement
  Lean 4 core plus hodge/InjUp1, hodge/QAbs. Proofs by hand.
-/
import hodge.InjUp1
import hodge.QAbs

namespace InjUp2
open Open.HodgeF LibRat Open.RQ P1OctBox QAbs

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "T2" => A ratR.one ratR.one

theorem sq_id (p r a b : Q) (hp : M p p = M a a) (hr : M r r = M b b) :
    A ratR.one (N (A (M a a) (M b b)))
      = A (M (A ratR.one (N (A p r))) (A ratR.one (A p r))) (M T2 (M p r)) := by
  rw [← hp, ← hr]
  lib_ring

/-- **The diamond lies in the unit disc.** -/
theorem sq_le_one (q : GQ) (h : ratPos.nn (A ratR.one (N (A (absQ q.1) (absQ q.2))))) :
    ratPos.nn (A ratR.one (N (gnorm2 q))) := by
  have e : A ratR.one (N (gnorm2 q))
      = A (M (A ratR.one (N (A (absQ q.1) (absQ q.2)))) (A ratR.one (A (absQ q.1) (absQ q.2))))
          (M T2 (M (absQ q.1) (absQ q.2))) :=
    sq_id (absQ q.1) (absQ q.2) q.1 q.2 (abs_sq q.1) (abs_sq q.2)
  rw [e]
  have h1 : ratPos.nn (A ratR.one (A (absQ q.1) (absQ q.2))) :=
    ratPos.nn_add _ _ one_nn (ratPos.nn_add _ _ (abs_nn _) (abs_nn _))
  exact ratPos.nn_add _ _ (ratPos.nn_mul _ _ h h1)
    (ratPos.nn_mul _ _ (ratPos.nn_add _ _ one_nn one_nn) (ratPos.nn_mul _ _ (abs_nn _) (abs_nn _)))

theorem fin_id (f Q1 Q2 W : Q) :
    A (M (A T2 T2) (M f f)) (N (M T2 W))
      = A (A (M (M f f) (M (A ratR.one Q1) (A ratR.one Q2))) (N (M T2 W)))
          (M (M f f) (A (M (A ratR.one (N Q1)) (A ratR.one Q2)) (M T2 (A ratR.one (N Q2))))) := by
  lib_ring

/-- **Close upper-face lines give |q' − q|^2 <= 2 f^2.** -/
theorem up_close2 (q q' : GQ) (f : Q)
    (hq : ratPos.nn (A ratR.one (N (A (absQ q.1) (absQ q.2)))))
    (hq' : ratPos.nn (A ratR.one (N (A (absQ q'.1) (absQ q'.2)))))
    (h : AngleLeN [(oneQ, zeroQ), q] [(oneQ, zeroQ), q'] f) :
    ratPos.nn (A (M (A T2 T2) (M f f)) (N (M T2 (gnorm2 (gsub q' q))))) := by
  rw [fin_id f (gnorm2 q) (gnorm2 q')]
  have hQ' : ratPos.nn (A ratR.one (gnorm2 q')) :=
    ratPos.nn_add _ _ one_nn (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _))
  exact ratPos.nn_add _ _ (InjUp1.up_close q q' f h)
    (ratPos.nn_mul _ _ (ratPos.nn_sq f)
      (ratPos.nn_add _ _ (ratPos.nn_mul _ _ (sq_le_one q hq) hQ')
        (ratPos.nn_mul _ _ (ratPos.nn_add _ _ one_nn one_nn) (sq_le_one q' hq'))))

end InjUp2

#print axioms InjUp2.sq_id
#print axioms InjUp2.sq_le_one
#print axioms InjUp2.fin_id
#print axioms InjUp2.up_close2
