/-
  hodge/RemDist.lean — HODGE goal HC-T1d-2c-6e1 (from a quadratic remainder bound to the C^1 clause of IsSmooth):
  if |r| <= L h^2 with L, e >= 0, |h| <= delta and delta L <= e, then the constant sequence r is within e |h| of 0
  in the sense of DistC (stmt/hodgef/Proj), for every approximation and every eta > 0:
      |r|^2 <= (L h^2)^2,  |h| <= delta,  delta L <= e   =>   DistC (fun _ => r) 0 (e |h|)          (rem_dist)
  Used with the remainder bounds RemOn of hodge/LipProd (hodge/ProdRem.prod_rem for the Segre product coordinates)
  and delta = e / (L + 1).
    nn_eq', rem_dist
  Lean 4 core plus hodge/P1OctC1, hodge/QLe. Proofs by hand.
-/
import hodge.P1OctC1
import hodge.QLe

namespace RemDist
open Open.HodgeF LibRat Open.RQ LibRing QAbs QLe TriangPt0

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem nn_eq' {x y : Q} (e : x = y) (h : ratPos.nn y) : ratPos.nn x := e ▸ h

/-- **A remainder of size L h^2 is within e |h| of 0 once delta L <= e.** -/
theorem rem_dist (r : GQ) (L h e δ : Q) (hL : ratPos.nn L) (he : ratPos.nn e) (hh : leQ (absQ h) δ)
    (hde : ratPos.nn (A e (N (M δ L))))
    (hr : ratPos.nn (A (M (M L (M h h)) (M L (M h h))) (N (gnorm2 r)))) :
    DistC (fun _ => r) zeroC (mulQ e (absQ h)) := fun η hη => ⟨0, fun _ _ => by
  show leQ (gnorm2 (gsub r gzero)) (mulQ (addQ (mulQ e (absQ h)) η) (addQ (mulQ e (absQ h)) η))
  rw [P1OctC1.gsub_zero]
  apply le_of_nn_sub
  have ha := abs_nn h
  have hη := nn_of_pos η hη
  have hd : ratPos.nn (subQ δ (absQ h)) := nn_sub_of_le hh
  have e1 : M h h = M (absQ h) (absQ h) := (abs_sq h).symm
  rw [e1] at hr
  show ratPos.nn (A (M (A (M e (absQ h)) η) (A (M e (absQ h)) η)) (N (gnorm2 r)))
  have hd' : ratPos.nn (A δ (N (absQ h))) := hd
  revert hr hd' ha
  generalize absQ h = a
  generalize gnorm2 r = G
  intro hr ha hd'
  exact nn_eq' (y := A (M (A η (M a (A (A e (N (M δ L))) (M L (A δ (N a))))))
      (A (A (M e a) η) (M L (M a a)))) (A (M (M L (M a a)) (M L (M a a))) (N G))) (by lib_ring)
    (ratPos.nn_add _ _
      (ratPos.nn_mul _ _ (ratPos.nn_add _ _ hη (ratPos.nn_mul _ _ ha (ratPos.nn_add _ _ hde (ratPos.nn_mul _ _ hL hd'))))
        (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ he ha) hη) (ratPos.nn_mul _ _ hL (ratPos.nn_mul _ _ ha ha))))
      hr)⟩

end RemDist

#print axioms RemDist.nn_eq'
#print axioms RemDist.rem_dist
