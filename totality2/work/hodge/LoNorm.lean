/-
  hodge/LoNorm.lean — HODGE goal HC-T1c-e4e (onto, lower case, the l¹ norm of a unit direction): for d with
  |d|² = 1 the number c = |d₁| + |d₂| (the lower chart's c, hodge/OctBis) satisfies 1 ≤ c and c² ≤ 2; so the
  bracket [0, 1/c] of hodge/LoMod lies in [0, 1] and its hypothesis c² ≤ 2 holds.
    sq_two     2 − c² = (|d₁| − |d₂|)²
    sq_one     c² − 1 = 2|d₁||d₂|
    ge_one     c ≥ 0 and c² ≥ 1 ⇒ c ≥ 1
    c_bounds   the statement
  Lean 4 core plus hodge/LoWedge, hodge/QAbs. Proofs by hand.
-/
import hodge.LoWedge
import hodge.QAbs

namespace LoNorm
open Open.HodgeF LibRat Open.RQ P1OctBox QBle LoWedge QAbs LibRing

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "q2" => ratR.add ratR.one ratR.one

theorem sq_two (D1 D2 : Q) (h1 : A (M D1 D1) (M D2 D2) = ratR.one) :
    ratPos.nn (A q2 (N (M (A D1 D2) (A D1 D2)))) := by
  have e : A q2 (N (M (A D1 D2) (A D1 D2)))
      = A (M (A D1 (N D2)) (A D1 (N D2))) (M q2 (A ratR.one (N (A (M D1 D1) (M D2 D2))))) := by
    lib_ring
  rw [e, h1]
  exact ratPos.nn_add _ _ (ratPos.nn_sq _) ⟨0, rfl⟩

theorem sq_one (D1 D2 : Q) (hD1 : ratPos.nn D1) (hD2 : ratPos.nn D2) (h1 : A (M D1 D1) (M D2 D2) = ratR.one) :
    ratPos.nn (A (M (A D1 D2) (A D1 D2)) (N ratR.one)) := by
  have e : A (M (A D1 D2) (A D1 D2)) (N ratR.one)
      = A (M q2 (M D1 D2)) (A (A (M D1 D1) (M D2 D2)) (N ratR.one)) := by
    lib_ring
  rw [e, h1]
  exact ratPos.nn_add _ _ (ratPos.nn_mul _ _ (ratPos.nn_add _ _ ⟨1, rfl⟩ ⟨1, rfl⟩) (ratPos.nn_mul _ _ hD1 hD2)) ⟨0, rfl⟩

/-- **c ≥ 0 and c² ≥ 1 ⇒ c ≥ 1.** -/
theorem ge_one (c : Q) (hc : ratPos.nn c) (h : ratPos.nn (A (M c c) (N ratR.one))) :
    ratPos.nn (A c (N ratR.one)) := by
  cases hb : bleQ c ratR.one with
  | false => exact QLe.nn_sub_of_le (ble_false hb)
  | true =>
    have h1 : ratPos.nn (A ratR.one (N c)) := QLe.nn_sub_of_le (ble_true hb)
    have e : A c (N ratR.one) = A (A (M c c) (N ratR.one)) (M c (A ratR.one (N c))) := by lib_ring
    rw [e]
    exact ratPos.nn_add _ _ h (ratPos.nn_mul _ _ hc h1)

/-- **The l¹ norm of a unit direction lies in [1, √2].** -/
theorem c_bounds (d : GQ) (hd : nd d = ratR.one) :
    ratPos.nn (A q2 (N (M (A (absQ d.1) (absQ d.2)) (A (absQ d.1) (absQ d.2)))))
    ∧ ratPos.nn (A (A (absQ d.1) (absQ d.2)) (N ratR.one)) := by
  have s1 : M (absQ d.1) (absQ d.1) = M d.1 d.1 := abs_sq d.1
  have s2 : M (absQ d.2) (absQ d.2) = M d.2 d.2 := abs_sq d.2
  have h1 : A (M (absQ d.1) (absQ d.1)) (M (absQ d.2) (absQ d.2)) = ratR.one := by
    rw [s1, s2]
    exact hd
  have hc : ratPos.nn (A (absQ d.1) (absQ d.2)) := ratPos.nn_add _ _ (abs_nn _) (abs_nn _)
  exact ⟨sq_two _ _ h1, ge_one _ hc (sq_one _ _ (abs_nn _) (abs_nn _) h1)⟩

end LoNorm

#print axioms LoNorm.sq_two
#print axioms LoNorm.sq_one
#print axioms LoNorm.ge_one
#print axioms LoNorm.c_bounds
