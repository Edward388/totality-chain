/-
  hodge/UpLoClose.lean — HODGE goal HC-T1c-f2c (xv) (upper/lower pairs, closeness of the points of |K|): the upper
  point Fv(q) (pole coordinate r = 1 - |q|_1 in place 4) and the lower point Fv5(q') (pole coordinate
  r' = 1 - |q'|_1 in place 5) are within 4D in every coordinate when
    |q1 - q1'| <= D, |q2 - q2'| <= D, r <= D, r' <= D,
  i.e. near the equator both pole coordinates are small and the four equator coordinates move as in
  hodge/PpLip.fv_close.
    up_lo_close    the statement
  Lean 4 core plus hodge/PpLip5. Proofs by hand.
-/
import hodge.PpLip5

namespace UpLoClose
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap P1OctBox QBle LibRing KPtUp KPtLo PpLip

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **An upper and a lower point near the equator are close.** -/
theorem up_lo_close (q q' : GQ) (D : Q) (hD : ratPos.nn D)
    (h1 : Bnd D (A q.1 (N q'.1))) (h2 : Bnd D (A q.2 (N q'.2)))
    (hr : Bnd D (A (A ratR.one (N (A (A (pp q.1) (pp (N q.1))) (A (pp q.2) (pp (N q.2)))))) (N ratR.zero)))
    (hr' : Bnd D (A (A ratR.one (N (A (A (pp q'.1) (pp (N q'.1))) (A (pp q'.2) (pp (N q'.2)))))) (N ratR.zero))) :
    CloseL (Fv q) (Fv5 q') (A (A D D) (A D D)) := by
  have b1 := pp_lip q.1 q'.1 D hD h1
  have b2 := pp_lip q.2 q'.2 D hD h2
  have b3 := pp_lip (N q.1) (N q'.1) D hD
    (bnd_neg D _ _ (by lib_ring : A (N q.1) (N (N q'.1)) = N (A q.1 (N q'.1))) h1)
  have b4 := pp_lip (N q.2) (N q'.2) D hD
    (bnd_neg D _ _ (by lib_ring : A (N q.2) (N (N q'.2)) = N (A q.2 (N q'.2))) h2)
  have b6 : Bnd D (A ratR.zero (N (A ratR.one (N (A (A (pp q'.1) (pp (N q'.1))) (A (pp q'.2) (pp (N q'.2)))))))) :=
    bnd_neg _ _ _ (by lib_ring) hr'
  intro i hi
  match i, hi with
  | 0, _ => exact abs_le _ _ (bnd_w D _ hD b1)
  | 1, _ => exact abs_le _ _ (bnd_w D _ hD b2)
  | 2, _ => exact abs_le _ _ (bnd_w D _ hD b3)
  | 3, _ => exact abs_le _ _ (bnd_w D _ hD b4)
  | 4, _ => exact abs_le _ _ (bnd_w D _ hD hr)
  | 5, _ => exact abs_le _ _ (bnd_w D _ hD b6)
  | i + 6, hi => exact (six_absurd i hi).elim

end UpLoClose

#print axioms UpLoClose.up_lo_close
