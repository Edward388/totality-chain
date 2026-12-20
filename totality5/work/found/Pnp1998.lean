/-
  T330 piece 1998. found/Pnp1998 -- the key cells of the honest cone items (route (a)-2, concrete
  checker H10 step (iv), PNP_MAP note 91 progress 683): the checker takes the key of cone item i from
  the predecessor table psPd at the item's node field. On the honest witness string the node field of
  item i is bitsW W (u_i + 1) (hon_item, Pnp1996), the predecessor table lies in the y copy (Bd, so the
  read moves to xsY: rdA_agr, Pnp1880), and the table fact of node u_i + 1 (TFH, Pnp1877, its second
  conjunct) says the cell holds u_i. So every item with node below the goal block has the key value u_i
  (hjf_hon): the hypothesis hjf of cov_jfB (Pnp1997).

  hjf_hon.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1996
import found.Pnp1880

namespace Found.Pnp1998

set_option autoImplicit false

open Found.Pnp774 (binV)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1653 (AllW nthL)
open Found.Pnp1385 (bitsW)
open Found.Pnp1430 (fN)
open Found.Pnp1438 (itemL)
open Found.Pnp1726 (nthN)

theorem hjf_hon (xs xs1 xsY : List (List Bool)) (k N W Q0 n j pcG T Y V : Nat) (Fi : Nat -> List (List Bool))
    (recsG : List (List Bool)) (roG : Nat -> Nat -> List Bool) (L : List Nat) (psPd : List Bool)
    (hxs : xs = Found.Pnp1989.honS xs1 xsY k N W Q0 n j pcG T Fi recsG roG)
    (hk : k < xs1.length) (hFl : forall i, (Fi i).length = 2 + 8 * T + 2 * T) (hFw : forall i, AllW W (Fi i))
    (hN : Q0 + 1 * W + n * itemL W T <= N)
    (hF : forall i, i < n -> nthL (Fi i) 0 = bitsW W (nthN L i + 1))
    (hA : Found.Pnp1880.AgB xs xsY k Y) (hB : Found.Pnp1880.Bd Y W psPd)
    (hT : forall i, i < n -> nthN L i + 1 < V ->
      nthN L i + 1 = binV (rdL xsY k (binV (rA psPd (bitsW W (nthN L i + 1)))) W []) + 1) :
    forall i, i < n -> nthN L i + 1 < V ->
      binV (rdL xs k (binV (rA psPd (fN xs k (Q0 + 1 * W + i * itemL W T) W 0))) W []) = nthN L i := by
  intro i hi hv
  have e : fN xs k (Q0 + 1 * W + i * itemL W T) W 0 = bitsW W (nthN L i + 1) := by
    show rdL xs k (Q0 + 1 * W + i * itemL W T + 0 * W) W [] = _
    rw [hxs, Found.Pnp1996.hon_item xs1 xsY k N W Q0 n j pcG T Fi recsG roG hk hFl hFw hN i 0 hi
      (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) (Nat.le_trans (Nat.le_add_right 2 (8 * T)) (Nat.le_add_right _ _)))]
    exact hF i hi
  rw [e, Found.Pnp1880.rdA_agr xs xsY k Y hA W psPd _ (Nat.le_of_eq (Found.Pnp1385.len_bitsW W _)) hB []]
  exact Nat.succ.inj (hT i hi hv).symm

end Found.Pnp1998

#print axioms Found.Pnp1998.hjf_hon
