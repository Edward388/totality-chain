/-
  T330 piece 1902. found/Pnp1902 -- the table skeleton at a node agrees on two witness lists that
  agree below Y (route (a)-2, PNP_MAP note 91 progress 568, completeness step H9d1e25-9u): the table
  cell of register r at node w (tbT, Pnp1415) reads s + wh + L bits from cPos psK w r. When these
  reads end by Y, two witness lists that agree below Y (AgB, Pnp1880) give the same cell (tbT_agr), and
  when this holds for every register r < K the table skeleton skH at node w is the same (skH_agr).
  This is the node-bounded agreement that moves the checker's skeleton on the block string to the
  fixed skeleton of the y copy (PNP_MAP progress 567, item (1)).

  add_le_l, tbT_agr, skH_agr.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1880
import found.Pnp1415
import found.Pnp1388

namespace Found.Pnp1902

set_option autoImplicit false

open Found.Pnp1289 (rdL)
open Found.Pnp1387 (skH)
open Found.Pnp1415 (tbT cPos)

theorem add_le_l (a b Y : Nat) (h : a + b <= Y) : a <= Y := Nat.le_trans (Nat.le_add_right a b) h

theorem tbT_agr (xs xs' : List (List Bool)) (k Y : Nat) (hA : Found.Pnp1880.AgB xs xs' k Y)
    (psK : Nat -> List Bool) (s wh L w r : Nat) (h : cPos psK w r + s + wh + L <= Y) :
    tbT xs k psK s wh L w r = tbT xs' k psK s wh L w r := by
  show (rdL xs k (cPos psK w r) s [], rdL xs k (cPos psK w r + s) wh [], rdL xs k (cPos psK w r + s + wh) L []) =
    (rdL xs' k (cPos psK w r) s [], rdL xs' k (cPos psK w r + s) wh [], rdL xs' k (cPos psK w r + s + wh) L [])
  rw [Found.Pnp1880.rdL_agr xs xs' k Y hA s (cPos psK w r) [] (add_le_l _ _ Y (add_le_l _ _ Y h)),
    Found.Pnp1880.rdL_agr xs xs' k Y hA wh (cPos psK w r + s) [] (add_le_l _ _ Y h),
    Found.Pnp1880.rdL_agr xs xs' k Y hA L (cPos psK w r + s + wh) [] h]

theorem skH_agr (xs xs' : List (List Bool)) (k Y : Nat) (hA : Found.Pnp1880.AgB xs xs' k Y)
    (psK : Nat -> List Bool) (s K wh L w : Nat) (h : forall r, r < K -> cPos psK w r + s + wh + L <= Y) :
    skH s K (tbT xs k psK s wh L) w = skH s K (tbT xs' k psK s wh L) w := by
  unfold skH
  apply Found.Pnp1388.skL_congr
  intro r hr
  rw [tbT_agr xs xs' k Y hA psK s wh L w r (h r hr)]

end Found.Pnp1902

#print axioms Found.Pnp1902.add_le_l
#print axioms Found.Pnp1902.tbT_agr
#print axioms Found.Pnp1902.skH_agr
