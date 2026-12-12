/-
  stmt/clay/PQId — T45C-b3: the scalar identities of the powers X^n = p_n I + q_n X (stmt/clay/PowSU2) of an
  element of the Lie algebra of SU(2),
      (I)  p_a p_b + delta q_a q_b = (-1)^a p_{a+b},     (II) p_a q_b - q_a p_b = (-1)^a q_{a+b},
  by simultaneous induction on a (pq_ids).  With AltFact.alt_zero they make every t^n coefficient (n ≥ 1) of the
  SU(2) equations at exp_n(tX) vanish.  Lean 4 core only, no axioms.
-/
import stmt.clay.PowSU2
import stmt.clay.AltFact

namespace Open.YangMillsC.PQId

open LibRat Open.YangMills Open.YangMillsC Open.YangMillsC.PowSU2 Open.YangMillsC.AltFact LibRing

/-- **(I) and (II)** -/
theorem pq_ids (X : LM) (a : Nat) : ∀ b,
    ratR.add (ratR.mul (pq X a).1 (pq X b).1) (ratR.mul (dl X) (ratR.mul (pq X a).2 (pq X b).2)) =
      ratR.mul (sgn a) (pq X (a + b)).1 ∧
    ratR.add (ratR.mul (pq X a).1 (pq X b).2) (ratR.neg (ratR.mul (pq X a).2 (pq X b).1)) =
      ratR.mul (sgn a) (pq X (a + b)).2 := by
  induction a with
  | zero =>
    intro b
    rw [Nat.zero_add]
    constructor
    · show ratR.add (ratR.mul ratR.one (pq X b).1) (ratR.mul (dl X) (ratR.mul ratR.zero (pq X b).2)) =
        ratR.mul ratR.one (pq X b).1
      lib_ring
    · show ratR.add (ratR.mul ratR.one (pq X b).2) (ratR.neg (ratR.mul ratR.zero (pq X b).1)) =
        ratR.mul ratR.one (pq X b).2
      lib_ring
  | succ a ih =>
    intro b
    have h := ih b
    rw [add_rc a b]
    constructor
    · show ratR.add (ratR.mul (ratR.neg (ratR.mul (dl X) (pq X a).2)) (pq X b).1)
          (ratR.mul (dl X) (ratR.mul (pq X a).1 (pq X b).2)) =
        ratR.mul (ratR.neg (sgn a)) (ratR.neg (ratR.mul (dl X) (pq X (a + b)).2))
      calc _ = ratR.mul (dl X) (ratR.add (ratR.mul (pq X a).1 (pq X b).2) (ratR.neg (ratR.mul (pq X a).2 (pq X b).1))) := by
            lib_ring
        _ = ratR.mul (dl X) (ratR.mul (sgn a) (pq X (a + b)).2) := by rw [h.2]
        _ = _ := by lib_ring
    · show ratR.add (ratR.mul (ratR.neg (ratR.mul (dl X) (pq X a).2)) (pq X b).2)
          (ratR.neg (ratR.mul (pq X a).1 (pq X b).1)) =
        ratR.mul (ratR.neg (sgn a)) (pq X (a + b)).1
      calc _ = ratR.neg (ratR.add (ratR.mul (pq X a).1 (pq X b).1) (ratR.mul (dl X) (ratR.mul (pq X a).2 (pq X b).2))) := by
            lib_ring
        _ = ratR.neg (ratR.mul (sgn a) (pq X (a + b)).1) := by rw [h.1]
        _ = _ := by lib_ring

end Open.YangMillsC.PQId

#print axioms Open.YangMillsC.PQId.pq_ids
