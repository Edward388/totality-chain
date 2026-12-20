/-
  T330 piece 1986. found/Pnp1986 -- the fields of the honest witness string read back (route (a)-2,
  concrete checker H10 step (iv), PNP_MAP note 91 progress 670): on the honest witness string of
  Pnp1985 (the y copy below Q0, the item list cnt :: Fs from Q0, the goal item fields FG from QG past the
  item list), the first field read at Q0 is the count field cnt (hon_cnt), and field t of the goal item
  read at QG + t W is field t of FG (hon_goal): the goal item sits outside the item list, so the item
  list placement leaves it unchanged (putFs_out, agree_congr).

  hon_cnt, hon_goal.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1985
import found.Pnp1655

namespace Found.Pnp1986

set_option autoImplicit false

open Found.Pnp774 (strAt)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1865 (setS)
open Found.Pnp1898 (fnL)
open Found.Pnp1653 (AllW putFs nthL)
open Found.Pnp1654 (putAll)
open Found.Pnp1430 (fN)

theorem hon_cnt (xs1 : List (List Bool)) (k N W Q0 : Nat) (cnt : List Bool) (Fs : List (List Bool)) (g : Nat -> Bool)
    (hk : k < xs1.length) (hc : cnt.length = W) (hw : AllW W Fs) (hn : Q0 + 0 * W + W <= N) :
    fN (setS xs1 k (fnL (putAll [] (putFs Q0 W (cnt :: Fs) g)) N)) k Q0 W 0 = cnt :=
  Found.Pnp1655.item_read _ k N W g [] (cnt :: Fs) Q0 0
    (Found.Pnp1898.str_place xs1 k N _ hk) ⟨hc, hw⟩ (Nat.zero_lt_succ _) hc (fun _ _ _ => True.intro) hn

theorem hon_goal (xs1 : List (List Bool)) (k N W Q0 QG t : Nat) (Fs FG : List (List Bool)) (gY : Nat -> Bool)
    (hk : k < xs1.length) (hw : AllW W Fs) (hwG : AllW W FG) (ht : t < FG.length) (hl : (nthL FG t).length = W)
    (hQ : Q0 + Fs.length * W <= QG) (hn : QG + t * W + W <= N) :
    rdL (setS xs1 k (fnL (putAll [] (putFs Q0 W Fs (putFs QG W FG gY))) N)) k (QG + t * W) W [] = nthL FG t := by
  have hs := Found.Pnp1898.str_place xs1 k N (putAll [] (putFs Q0 W Fs (putFs QG W FG gY))) hk
  rw [Found.Pnp1651.rdL_of _ k _ N hs W (QG + t * W) [] hn]
  have ha := Found.Pnp1653.fld_agree W gY FG QG t hwG ht
  have hb : Found.Pnp1652.Agree (putFs Q0 W Fs (putFs QG W FG gY)) (QG + t * W) (rA (nthL FG t) []) :=
    Found.Pnp1652.agree_congr _ _ (rA (nthL FG t) []) (QG + t * W)
      (fun p hp _ => Found.Pnp1653.putFs_out W _ Fs Q0 p hw
        (Or.inr (Nat.le_trans hQ (Nat.le_trans (Nat.le_add_right QG (t * W)) hp)))) ha
  have hc := Found.Pnp1652.cell_val _ (QG + t * W) (nthL FG t) hb
  rw [hl] at hc
  exact hc

end Found.Pnp1986

#print axioms Found.Pnp1986.hon_cnt
#print axioms Found.Pnp1986.hon_goal
