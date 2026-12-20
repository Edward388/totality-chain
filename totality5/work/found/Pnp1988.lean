/-
  T330 piece 1988. found/Pnp1988 -- the item list length and count of the honest witness string (route
  (a)-2, concrete checker H10 step (iv), PNP_MAP note 91 progress 672): an item itemF W u pc recs ro T
  with 8 T record fields has 2 + 8 T + 2 T fields (item_len); so the item list cnt :: catF Fi n of n
  such items ends at Q0 + 1 W + n itemL W T (list_end), which is where the goal item is placed (the
  item position of index n in the checker). With cnt = bitsW W n and n < 2^W the count field read at Q0
  is n (hon_count): the hypothesis hcount of the checker step.

  item_len, list_end, hon_count.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1987
import found.Pnp1850
import found.Pnp1438
import lib.Semi

namespace Found.Pnp1988

set_option autoImplicit false

open Found.Pnp774 (binV)
open Found.Pnp1865 (setS)
open Found.Pnp1898 (fnL)
open Found.Pnp1653 (AllW putFs)
open Found.Pnp1654 (putAll)
open Found.Pnp1430 (fN)
open Found.Pnp1385 (bitsW)
open Found.Pnp1849 (itemF roL)
open Found.Pnp1850 (catF)
open Found.Pnp1438 (itemL)

theorem item_len (W u pc T : Nat) (recs : List (List Bool)) (ro : Nat -> Nat -> List Bool) (hr : recs.length = 8 * T) :
    (itemF W u pc recs ro T).length = 2 + 8 * T + 2 * T := by
  show (recs ++ roL ro T).length + 1 + 1 = 2 + 8 * T + 2 * T
  rw [Found.Pnp1849.len_app', hr, Found.Pnp1849.len_roL]
  lib_nat

theorem list_end (Q0 W T n : Nat) (cnt : List Bool) (Fi : Nat -> List (List Bool))
    (hl : forall i, (Fi i).length = 2 + 8 * T + 2 * T) :
    Q0 + (cnt :: catF Fi n).length * W = Q0 + 1 * W + n * itemL W T := by
  show Q0 + ((catF Fi n).length + 1) * W = Q0 + 1 * W + n * itemL W T
  rw [Found.Pnp1850.len_catF Fi _ hl n]
  show Q0 + (n * (2 + 8 * T + 2 * T) + 1) * W = Q0 + 1 * W + n * (1 * W + 1 * W + 8 * W * T + T * (2 * W))
  lib_nat

theorem hon_count (xs1 : List (List Bool)) (k N W Q0 n : Nat) (Fs : List (List Bool)) (g : Nat -> Bool)
    (hk : k < xs1.length) (hw : AllW W Fs) (hn : Q0 + 0 * W + W <= N) (hlt : n < Found.Pnp1179.pw 2 W) :
    binV (fN (setS xs1 k (fnL (putAll [] (putFs Q0 W (bitsW W n :: Fs) g)) N)) k Q0 W 0) = n := by
  rw [Found.Pnp1986.hon_cnt xs1 k N W Q0 (bitsW W n) Fs g hk (Found.Pnp1385.len_bitsW W n) hw hn]
  exact Found.Pnp1385.binV_bitsW W n hlt

end Found.Pnp1988

#print axioms Found.Pnp1988.item_len
#print axioms Found.Pnp1988.list_end
#print axioms Found.Pnp1988.hon_count
