/-
  hodge/PpLip5.lean — HODGE goal HC-T1c-f2b (uniform injectivity, lower simplices, Lipschitz step): the point map
  Fv5 of hodge/KPtLo (Fv with the two pole coordinates exchanged) moves by at most 4D in every coordinate when both
  coordinates of q move by at most D, exactly as hodge/PpLip.fv_close for Fv:
    |q1 − q1'| <= D, |q2 − q2'| <= D   ⇒   CloseL (Fv5 q) (Fv5 q') (4D).
    fv5_close    the statement
  Lean 4 core plus hodge/KPtLo, hodge/PpLip. Proofs by hand.
-/
import hodge.KPtLo
import hodge.PpLip

namespace PpLip5
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap P1OctBox QBle LibRing KPtUp KPtLo PpLip

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **Close chart values give close points of |K| (lower simplices).** -/
theorem fv5_close (q q' : GQ) (D : Q) (hD : ratPos.nn D)
    (h1 : Bnd D (A q.1 (N q'.1))) (h2 : Bnd D (A q.2 (N q'.2))) :
    CloseL (Fv5 q) (Fv5 q') (A (A D D) (A D D)) := by
  have b1 := pp_lip q.1 q'.1 D hD h1
  have b2 := pp_lip q.2 q'.2 D hD h2
  have b3 := pp_lip (N q.1) (N q'.1) D hD
    (bnd_neg D _ _ (by lib_ring : A (N q.1) (N (N q'.1)) = N (A q.1 (N q'.1))) h1)
  have b4 := pp_lip (N q.2) (N q'.2) D hD
    (bnd_neg D _ _ (by lib_ring : A (N q.2) (N (N q'.2)) = N (A q.2 (N q'.2))) h2)
  have b5 : Bnd (A (A D D) (A D D))
      (A (A ratR.one (N (A (A (pp q.1) (pp (N q.1))) (A (pp q.2) (pp (N q.2))))))
         (N (A ratR.one (N (A (A (pp q'.1) (pp (N q'.1))) (A (pp q'.2) (pp (N q'.2)))))))) :=
    bnd_neg _ _ _ (by lib_ring)
      (bnd_add _ _ _ _ (bnd_add _ _ _ _ b1 b3) (bnd_add _ _ _ _ b2 b4))
  have h4 : ratPos.nn (A (A D D) (A D D)) :=
    ratPos.nn_add _ _ (ratPos.nn_add _ _ hD hD) (ratPos.nn_add _ _ hD hD)
  intro i hi
  match i, hi with
  | 0, _ => exact abs_le _ _ (bnd_w D _ hD b1)
  | 1, _ => exact abs_le _ _ (bnd_w D _ hD b2)
  | 2, _ => exact abs_le _ _ (bnd_w D _ hD b3)
  | 3, _ => exact abs_le _ _ (bnd_w D _ hD b4)
  | 4, _ => exact abs_le _ _ (bnd_zero _ h4)
  | 5, _ => exact abs_le _ _ b5
  | i + 6, hi => exact (six_absurd i hi).elim

end PpLip5

#print axioms PpLip5.fv5_close
