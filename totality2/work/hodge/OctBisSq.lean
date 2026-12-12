/-
  hodge/OctBisSq.lean — HODGE goal HC-T1c-e3c (onto, lower half): the bisection of hodge/OctBis with the squared test
  "f(r)² ≥ U" (U = |u|² for a Gaussian rational target u, so no square root is taken), cross-multiplied with
  fn = c r², fd = r² + 1 − c r:
    tst2           tst2 c U r = bleQ (U · fd²) fn²
    bis_bracket2   from a bracket, after k halvings: U·fd(lo_k)² − fn(lo_k)² ≥ 0, fn(hi_k)² − U·fd(hi_k)² ≥ 0,
                   2^k (hi_k − lo_k) = hi − lo
    close2_id      G·S − (fn(hi)² − U fd(hi)²)·fd(lo)² = (G − D)·S + fd(hi)²·(U fd(lo)² − fn(lo)²)
                   (D = fn(hi)fd(lo) − fn(lo)fd(hi), S = fn(hi)fd(lo) + fn(lo)fd(hi))
    hi_close2      0 ≤ (fn(hi)² − U fd(hi)²)·fd(lo)² ≤ c (hi − lo)(lo + hi)·S
  Lean 4 core plus hodge/OctBis. Proofs by hand.
-/
import hodge.OctBis

namespace OctBisSq
open Open.HodgeF LibRat Open.RQ P1OctBox Bisect QBle OctBis

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- The squared bisection test f(r)² ≥ U, cross-multiplied. -/
def tst2 (c U : Q) (r : Q) : Bool := bleQ (M U (M (fd c r) (fd c r))) (M (fn c r) (fn c r))

theorem lo_le2 (c U r : Q) (h : tst2 c U r = false) :
    ratPos.nn (A (M U (M (fd c r) (fd c r))) (N (M (fn c r) (fn c r)))) :=
  QLe.nn_sub_of_le (ble_false h)

theorem hi_le2 (c U r : Q) (h : tst2 c U r = true) :
    ratPos.nn (A (M (fn c r) (fn c r)) (N (M U (M (fd c r) (fd c r))))) :=
  QLe.nn_sub_of_le (ble_true h)

/-- **Squared bisection bracket for the lower chart.** -/
theorem bis_bracket2 (c U : Q) (k : Nat) (iv : Q × Q) (h0 : tst2 c U iv.1 = false) (h1 : tst2 c U iv.2 = true) :
    ratPos.nn (A (M U (M (fd c (bis (tst2 c U) k iv).1) (fd c (bis (tst2 c U) k iv).1)))
      (N (M (fn c (bis (tst2 c U) k iv).1) (fn c (bis (tst2 c U) k iv).1))))
    ∧ ratPos.nn (A (M (fn c (bis (tst2 c U) k iv).2) (fn c (bis (tst2 c U) k iv).2))
      (N (M U (M (fd c (bis (tst2 c U) k iv).2) (fd c (bis (tst2 c U) k iv).2)))))
    ∧ M (pw k) (wid (bis (tst2 c U) k iv)) = wid iv := by
  have b := bis_inv (tst2 c U) k iv h0 h1
  exact ⟨lo_le2 c U _ b.1, hi_le2 c U _ b.2, bis_width (tst2 c U) k iv⟩

theorem close2_id (G U nh nl dh dl : Q) :
    A (M G (A (M nh dl) (M nl dh))) (N (M (A (M nh nh) (N (M U (M dh dh)))) (M dl dl)))
      = A (M (A G (N (A (M nh dl) (N (M nl dh))))) (A (M nh dl) (M nl dh)))
          (M (M dh dh) (A (M U (M dl dl)) (N (M nl nl)))) := by
  lib_ring

/-- **The upper end of the squared bracket is close to the target**:
  0 ≤ (fn(hi)² − U fd(hi)²)·fd(lo)² ≤ c (hi − lo)(lo + hi)·(fn(hi)fd(lo) + fn(lo)fd(hi)). -/
theorem hi_close2 (c U lo hi : Q) (hc : ratPos.nn c) (hlo : ratPos.nn lo) (hw : ratPos.nn (A hi (N lo)))
    (hS : ratPos.nn (A (M (fn c hi) (fd c lo)) (M (fn c lo) (fd c hi))))
    (hl : ratPos.nn (A (M U (M (fd c lo) (fd c lo))) (N (M (fn c lo) (fn c lo)))))
    (hh : ratPos.nn (A (M (fn c hi) (fn c hi)) (N (M U (M (fd c hi) (fd c hi)))))) :
    ratPos.nn (M (A (M (fn c hi) (fn c hi)) (N (M U (M (fd c hi) (fd c hi))))) (M (fd c lo) (fd c lo))) ∧
    ratPos.nn (A (M (M (M c (A hi (N lo))) (A lo hi)) (A (M (fn c hi) (fd c lo)) (M (fn c lo) (fd c hi))))
      (N (M (A (M (fn c hi) (fn c hi)) (N (M U (M (fd c hi) (fd c hi))))) (M (fd c lo) (fd c lo))))) := by
  refine ⟨ratPos.nn_mul _ _ hh (ratPos.nn_sq _), ?_⟩
  rw [close2_id]
  exact ratPos.nn_add _ _ (ratPos.nn_mul _ _ (rad_gap c lo hi hc hlo hw) hS)
    (ratPos.nn_mul _ _ (ratPos.nn_sq _) hl)

end OctBisSq

#print axioms OctBisSq.tst2
#print axioms OctBisSq.lo_le2
#print axioms OctBisSq.hi_le2
#print axioms OctBisSq.bis_bracket2
#print axioms OctBisSq.close2_id
#print axioms OctBisSq.hi_close2
