/-
  hodge/OctBis.lean — HODGE goal HC-T1c-e2c (onto, lower half): the bisection of hodge/Bisect run with the test
  "f(r) ≥ u" for the lower-chart modulus f(r) = c r² / (r² + 1 − c r) of hodge/OctRad, compared by hodge/QBle in
  cross-multiplied form (fn = c r², fd = r² + 1 − c r):
    tst          tst c u r = bleQ (u · fd) fn
    bis_bracket  from a bracket (test false at lo, true at hi), after k halvings
                 u · fd(lo_k) − fn(lo_k) ≥ 0,  fn(hi_k) − u · fd(hi_k) ≥ 0,  2^k (hi_k − lo_k) = hi − lo
    bis_wnn      0 ≤ hi − lo ⇒ 0 ≤ hi_k − lo_k
    rad_gap      fn(hi)·fd(lo) − fn(lo)·fd(hi) ≤ c (hi − lo)(lo + hi)   (0 ≤ lo ≤ hi, c ≥ 0)
  Lean 4 core plus hodge/Bisect, hodge/QBle, hodge/QLe. Proofs by hand.
-/
import hodge.Bisect
import hodge.QBle
import hodge.QLe

namespace OctBis
open Open.HodgeF LibRat Open.RQ P1OctBox Bisect QBle

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- Numerator c r² of the lower-chart modulus. -/
def fn (c r : Q) : Q := M c (M r r)

/-- Denominator r² + 1 − c r of the lower-chart modulus. -/
def fd (c r : Q) : Q := A (A (M r r) ratR.one) (N (M c r))

/-- The bisection test f(r) ≥ u, cross-multiplied. -/
def tst (c u : Q) (r : Q) : Bool := bleQ (M u (fd c r)) (fn c r)

theorem lo_le (c u r : Q) (h : tst c u r = false) : ratPos.nn (A (M u (fd c r)) (N (fn c r))) :=
  QLe.nn_sub_of_le (ble_false h)

theorem hi_le (c u r : Q) (h : tst c u r = true) : ratPos.nn (A (fn c r) (N (M u (fd c r)))) :=
  QLe.nn_sub_of_le (ble_true h)

/-- **Bisection bracket for the lower chart**: after k halvings the target modulus u stays between f(lo_k) and
  f(hi_k) (cross-multiplied) and the bracket width is the initial width divided by 2^k. -/
theorem bis_bracket (c u : Q) (k : Nat) (iv : Q × Q) (h0 : tst c u iv.1 = false) (h1 : tst c u iv.2 = true) :
    ratPos.nn (A (M u (fd c (bis (tst c u) k iv).1)) (N (fn c (bis (tst c u) k iv).1)))
    ∧ ratPos.nn (A (fn c (bis (tst c u) k iv).2) (N (M u (fd c (bis (tst c u) k iv).2))))
    ∧ M (pw k) (wid (bis (tst c u) k iv)) = wid iv := by
  have b := bis_inv (tst c u) k iv h0 h1
  exact ⟨lo_le c u _ b.1, hi_le c u _ b.2, bis_width (tst c u) k iv⟩

theorem bis_wnn (c u : Q) (k : Nat) (iv : Q × Q) (h : ratPos.nn (wid iv)) :
    ratPos.nn (wid (bis (tst c u) k iv)) :=
  bis_nn (tst c u) k iv h

theorem gap_id (c lo hi : Q) :
    A (M (M c (A hi (N lo))) (A lo hi)) (N (A (M (fn c hi) (fd c lo)) (N (M (fn c lo) (fd c hi)))))
      = M (M c (A hi (N lo))) (M hi (M c lo)) := by
  show A (M (M c (A hi (N lo))) (A lo hi)) (N (A (M (M c (M hi hi)) (A (A (M lo lo) ratR.one) (N (M c lo))))
      (N (M (M c (M lo lo)) (A (A (M hi hi) ratR.one) (N (M c hi))))))) = _
  lib_ring

/-- **Bracket gap of the lower-chart modulus** (cross-multiplied): for 0 ≤ lo ≤ hi and c ≥ 0,
  fn(hi)·fd(lo) − fn(lo)·fd(hi) ≤ c (hi − lo)(lo + hi). -/
theorem rad_gap (c lo hi : Q) (hc : ratPos.nn c) (hlo : ratPos.nn lo) (hw : ratPos.nn (A hi (N lo))) :
    ratPos.nn (A (M (M c (A hi (N lo))) (A lo hi)) (N (A (M (fn c hi) (fd c lo)) (N (M (fn c lo) (fd c hi)))))) := by
  rw [gap_id]
  have hhi : ratPos.nn hi := by
    have e : hi = A lo (A hi (N lo)) := by lib_ring
    rw [e]; exact ratPos.nn_add _ _ hlo hw
  exact ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hc hw) (ratPos.nn_mul _ _ hhi (ratPos.nn_mul _ _ hc hlo))

end OctBis

#print axioms OctBis.lo_le
#print axioms OctBis.hi_le
#print axioms OctBis.bis_bracket
#print axioms OctBis.bis_wnn
#print axioms OctBis.gap_id
#print axioms OctBis.rad_gap
