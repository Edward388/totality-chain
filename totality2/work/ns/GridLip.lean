/-
  ns/GridLip.lean — T37 goal NS-CN1c-6 (the neighbour condition of ns/GridFix): if the unclamped targets of grid
  neighbours differ by at most dY in each coordinate and L ≥ dY + h, then the displacements of the clamped map
  (ns/GridFix.disp) differ by at most L (ns/ClampLip.clamp_lip, ns/GridMap.gs_close).
    grid_lip    the statement for one pair and one coordinate
  Lean 4 core plus ns/GridFix, ns/ClampLip. Proofs by hand.
-/
import ns.GridFix
import ns.ClampLip

namespace GridLip
open Kuhn3 LibRat LibRing BoxClamp ClampFix ClampLip GridMap GridFix

local notation "A" => ratR.add
local notation "N" => ratR.neg

/-- **Neighbouring displacements differ by at most L.** -/
theorem grid_lip (h L dY : Q) (hh : ratPos.nn h) (hdY : ratPos.nn dY) (K : Nat) (y : List Nat → Nat → Q)
    (v w : List Nat) (q : Nat) (hc : atN v q ≤ atN w q + 1)
    (hy2 : ratPos.nn (A dY (A (y v q) (N (y w q)))))
    (hy1 : ratPos.nn (A dY (N (A (y v q) (N (y w q))))))
    (hL : ratPos.nn (A (A L (N dY)) (N h))) :
    ratPos.nn (A (A L (disp h K y v q)) (N (disp h K y w q))) := by
  have hρ : ratPos.nn (ratR.mul h (castN ratR K)) := ratPos.nn_mul _ _ hh (castN_nn K)
  have hcl := (clamp_lip (ratR.mul h (castN ratR K)) (y v q) (y w q) dY hρ hdY hy1 hy2).2
  have hs := gs_close h hh K v w q hc
  unfold disp
  exact nn_of_eq (ratPos.nn_add _ _ (ratPos.nn_add _ _ hL hcl) hs) (by lib_ring)

end GridLip

#print axioms GridLip.grid_lip
