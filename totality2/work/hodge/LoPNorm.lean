/-
  hodge/LoPNorm.lean — HODGE goal HC-T1c-e4f (the chart point is not small): for c² ≤ 2 the denominator
  fd = r² + 1 − c r satisfies 2 fd ≥ 1 (2(2 fd − 1) = (2r − c)² + 2 − c²), so the lower-chart point
  p = (fn·conj(d), fd) has 4|p|² ≥ 4 fd² ≥ 1 for every depth: the uniform lower bound hodge/LoCase.lo_case asks for.
    half_nn     2x ≥ 0 ⇒ x ≥ 0
    fd_half     2 fd ≥ 1
    p_norm      4|p|² ≥ 1
  Lean 4 core plus hodge/OctBis. Proofs by hand.
-/
import hodge.OctBis

namespace LoPNorm
open Open.HodgeF LibRat Open.RQ P1OctBox OctBis

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "q2" => ratR.add ratR.one ratR.one

theorem half_nn (x : Q) (h : ratPos.nn (M q2 x)) : ratPos.nn x := by
  cases rat_total x with
  | inl hx => exact hx
  | inr hn =>
    have hm : ratPos.nn (N (M q2 x)) := by
      have e : N (M q2 x) = A (N x) (N x) := by lib_ring
      rw [e]
      exact ratPos.nn_add _ _ hn hn
    have hz : M q2 x = ratR.zero := rat_antisymm _ h hm
    have e : x = A (M q2 x) (N x) := by lib_ring
    rw [e, hz]
    have e2 : A ratR.zero (N x) = N x := by lib_ring
    rw [e2]
    exact hn

/-- **The denominator is at least 1/2.** -/
theorem fd_half (c r : Q) (hc2 : ratPos.nn (A q2 (N (M c c)))) :
    ratPos.nn (A (M q2 (fd c r)) (N ratR.one)) := by
  apply half_nn
  have e : M q2 (A (M q2 (fd c r)) (N ratR.one))
      = A (M (A (M q2 r) (N c)) (A (M q2 r) (N c))) (A q2 (N (M c c))) := by
    unfold fd
    lib_ring
  rw [e]
  exact ratPos.nn_add _ _ (ratPos.nn_sq _) hc2

/-- **4|p|² ≥ 1 for the lower-chart point.** -/
theorem p_norm (c r : Q) (d : GQ) (hc2 : ratPos.nn (A q2 (N (M c c)))) :
    ratPos.nn (A (M (M q2 q2) (A (A ratR.zero (gnorm2 (M (fn c r) d.1, N (M (fn c r) d.2)))) (gnorm2 (fd c r, ratR.zero))))
      (N ratR.one)) := by
  have h := fd_half c r hc2
  have one_le : ratPos.nn (A (A (M q2 (fd c r)) (N ratR.one)) (M q2 ratR.one)) := by
    have e : A (A (M q2 (fd c r)) (N ratR.one)) (M q2 ratR.one)
        = A (A (A (M q2 (fd c r)) (N ratR.one)) ratR.one) ratR.one := by lib_ring
    rw [e]
    exact ratPos.nn_add _ _ (ratPos.nn_add _ _ h P1OctBox.one_nn) P1OctBox.one_nn
  have hprod := ratPos.nn_mul _ _ h one_le
  have four_nn : ratPos.nn (M q2 q2) :=
    ratPos.nn_mul _ _ (ratPos.nn_add _ _ P1OctBox.one_nn P1OctBox.one_nn) (ratPos.nn_add _ _ P1OctBox.one_nn P1OctBox.one_nn)
  have hG := ratPos.nn_mul _ _ four_nn
    (ratPos.nn_add _ _ (ratPos.nn_sq (M (fn c r) d.1)) (ratPos.nn_sq (N (M (fn c r) d.2))))
  show ratPos.nn (A (M (M q2 q2) (A (A ratR.zero (A (M (M (fn c r) d.1) (M (fn c r) d.1))
      (M (N (M (fn c r) d.2)) (N (M (fn c r) d.2))))) (A (M (fd c r) (fd c r)) (M ratR.zero ratR.zero))))
      (N ratR.one))
  have e : A (M (M q2 q2) (A (A ratR.zero (A (M (M (fn c r) d.1) (M (fn c r) d.1))
      (M (N (M (fn c r) d.2)) (N (M (fn c r) d.2))))) (A (M (fd c r) (fd c r)) (M ratR.zero ratR.zero))))
      (N ratR.one)
      = A (M (A (M q2 (fd c r)) (N ratR.one)) (A (A (M q2 (fd c r)) (N ratR.one)) (M q2 ratR.one)))
        (M (M q2 q2) (A (M (M (fn c r) d.1) (M (fn c r) d.1)) (M (N (M (fn c r) d.2)) (N (M (fn c r) d.2))))) := by
    generalize fd c r = F
    generalize fn c r = G
    generalize d.1 = a
    generalize d.2 = b
    lib_ring
  rw [e]
  exact ratPos.nn_add _ _ hprod hG

end LoPNorm

#print axioms LoPNorm.half_nn
#print axioms LoPNorm.fd_half
#print axioms LoPNorm.p_norm
