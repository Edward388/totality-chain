/-
  hodge/CircDir.lean — HODGE goal HC-T1c-e3c (onto, directions): rational directions on the unit circle and a
  bisection that turns them towards a given vector (a, b). The rational point of parameter t is (1 − t², 2t) / (1 + t²):
    circ_id    (1 − t²)² + (2t)² = (1 + t²)²                      (so it lies on the unit circle)
    wq         the wedge a·2t − b·(1 − t²) of (a, b) with (1 − t², 2t)
    wq_gap     wq(hi) − wq(lo) = (hi − lo)(b(hi + lo) + 2a)
    tstD       the test wq(t) ≥ 0 (hodge/QBle), bisected by hodge/Bisect
    dir_bracket  after k halvings wq(lo_k) ≤ 0 ≤ wq(hi_k) and 2^k (hi_k − lo_k) = hi − lo
    dir_close  0 ≤ wq(hi) ≤ (hi − lo)(b(hi + lo) + 2a)  when wq(lo) ≤ 0 ≤ wq(hi)
  so the wedge, hence the angle, between (a, b) and the direction of parameter hi_k is at most of order 2^{-k}.
  Lean 4 core plus hodge/Bisect, hodge/QBle, hodge/QLe. Proofs by hand.
-/
import hodge.Bisect
import hodge.QBle
import hodge.QLe

namespace CircDir
open Open.HodgeF LibRat Open.RQ P1OctBox Bisect QBle

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "q2" => ratR.add ratR.one ratR.one

theorem circ_id (t : Q) :
    A (M (A ratR.one (N (M t t))) (A ratR.one (N (M t t)))) (M (M q2 t) (M q2 t))
      = M (A ratR.one (M t t)) (A ratR.one (M t t)) := by
  lib_ring

/-- The wedge of (a, b) with (1 − t², 2t). -/
def wq (a b t : Q) : Q := A (M a (M q2 t)) (N (M b (A ratR.one (N (M t t)))))

theorem wq_gap (a b lo hi : Q) :
    A (wq a b hi) (N (wq a b lo)) = M (A hi (N lo)) (A (M b (A hi lo)) (M q2 a)) := by
  show A (A (M a (M q2 hi)) (N (M b (A ratR.one (N (M hi hi))))))
      (N (A (M a (M q2 lo)) (N (M b (A ratR.one (N (M lo lo))))))) = _
  lib_ring

/-- The test wq(t) ≥ 0. -/
def tstD (a b : Q) (t : Q) : Bool := bleQ zeroQ (wq a b t)

theorem lo_neg (a b t : Q) (h : tstD a b t = false) : ratPos.nn (A zeroQ (N (wq a b t))) :=
  QLe.nn_sub_of_le (ble_false h)

theorem hi_pos (a b t : Q) (h : tstD a b t = true) : ratPos.nn (A (wq a b t) (N zeroQ)) :=
  QLe.nn_sub_of_le (ble_true h)

/-- **Bisection bracket for the direction**. -/
theorem dir_bracket (a b : Q) (k : Nat) (iv : Q × Q) (h0 : tstD a b iv.1 = false) (h1 : tstD a b iv.2 = true) :
    ratPos.nn (A zeroQ (N (wq a b (bis (tstD a b) k iv).1)))
    ∧ ratPos.nn (A (wq a b (bis (tstD a b) k iv).2) (N zeroQ))
    ∧ M (pw k) (wid (bis (tstD a b) k iv)) = wid iv := by
  have bb := bis_inv (tstD a b) k iv h0 h1
  exact ⟨lo_neg a b _ bb.1, hi_pos a b _ bb.2, bis_width (tstD a b) k iv⟩

theorem close_id (a b lo hi : Q) :
    A (M (A hi (N lo)) (A (M b (A hi lo)) (M q2 a))) (N (A (wq a b hi) (N zeroQ)))
      = A zeroQ (N (wq a b lo)) := by
  rw [← wq_gap a b lo hi]
  generalize wq a b hi = X
  generalize wq a b lo = Y
  show A (A X (N Y)) (N (A X (N zeroQ))) = A zeroQ (N Y)
  have z : zeroQ = ratR.zero := rfl
  rw [z]
  lib_ring

/-- **The upper end of the bracket has a small wedge**: 0 ≤ wq(hi) ≤ (hi − lo)(b(hi + lo) + 2a). -/
theorem dir_close (a b lo hi : Q) (hl : ratPos.nn (A zeroQ (N (wq a b lo)))) (hh : ratPos.nn (A (wq a b hi) (N zeroQ))) :
    ratPos.nn (A (wq a b hi) (N zeroQ)) ∧
    ratPos.nn (A (M (A hi (N lo)) (A (M b (A hi lo)) (M q2 a))) (N (A (wq a b hi) (N zeroQ)))) := by
  refine ⟨hh, ?_⟩
  rw [close_id]
  exact hl

end CircDir

#print axioms CircDir.circ_id
#print axioms CircDir.wq_gap
#print axioms CircDir.lo_neg
#print axioms CircDir.hi_pos
#print axioms CircDir.dir_bracket
#print axioms CircDir.close_id
#print axioms CircDir.dir_close
