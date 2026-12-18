/-
  T330 piece 1682. found/Pnp1682 -- the honest string reads back (route (a)-2, PNP_MAP note 91
  progress 331, completeness step H6n): the honest string is the pointer cells allC M Sl Vs over the
  item field list from Q0. When the nodes are distinct, each node's layout is ordered below M
  (GapFrom, Pnp1681) and the item list starts at or above M (w + 1) for every node, the cells are
  pairwise disjoint and the item region is outside them (hon_pd, hon_out). Then a pointer cell reads
  back its value (hon_ptr, from ptr_read Pnp1680) and an item field reads back its field
  (hon_item, from item_fld_read Pnp1675).

  hon_pd, hon_out, hon_ptr, hon_item.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1680
import found.Pnp1681
import found.Pnp1675

namespace Found.Pnp1682

set_option autoImplicit false

open Found.Pnp774 (strAt binV)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1653 (AllW nthL putFs)
open Found.Pnp1654 (PD AllOut putAll)
open Found.Pnp1679 (Lay allC MemN DistN ElemD)
open Found.Pnp1681 (GapFrom)

theorem hon_pd (M : Nat) (Sl : Lay) (Vs : List Nat) (hd : DistN Vs) (hg : forall w, MemN w Vs -> GapFrom M w 0 Sl) :
    PD (allC M Sl Vs) :=
  Found.Pnp1679.allC_pd M Sl Vs hd (fun w hw => Found.Pnp1681.gap_fit M w 0 Sl (hg w hw))
    (fun w hw => Found.Pnp1681.gap_pd M w 0 Sl (hg w hw))

theorem hon_out (M Q0 : Nat) (Sl : Lay) (Vs : List Nat) (hg : forall w, MemN w Vs -> GapFrom M w 0 Sl)
    (hq : forall w, MemN w Vs -> M * (w + 1) <= Q0) : forall p, Q0 <= p -> AllOut p (allC M Sl Vs) :=
  fun p hp => Found.Pnp1679.allC_out M Q0 p Sl hp Vs (fun w hw => Found.Pnp1681.gap_fit M w 0 Sl (hg w hw)) hq

/-- A pointer cell of the honest string reads back. -/
theorem hon_ptr (xs : List (List Bool)) (k n W Q0 : Nat) (g : Nat -> Bool) (Sl : Lay) (Vs : List Nat)
    (Fall : List (List Bool)) (ps jv : List Bool) (f : Nat -> List Bool)
    (hs : forall p, p < n -> strAt xs k p =
      some (putAll (allC (Found.Pnp676.p2 ps.length) Sl Vs) (putFs Q0 W Fall g) p))
    (hd : DistN Vs) (hg : forall w, MemN w Vs -> GapFrom (Found.Pnp676.p2 ps.length) w 0 Sl)
    (hl : ElemD (Found.Pnp676.val ps, f) Sl) (hv : MemN (binV jv) Vs)
    (hn : binV (rA ps jv) + (f (binV jv)).length <= n) :
    rdL xs k (binV (rA ps jv)) (f (binV jv)).length [] = f (binV jv) :=
  Found.Pnp1680.ptr_read xs k n _ Sl Vs ps jv f hs (hon_pd _ Sl Vs hd hg) hl hv hn

/-- An item field of the honest string reads back. -/
theorem hon_item (xs : List (List Bool)) (k n W M Q0 : Nat) (g : Nat -> Bool) (Sl : Lay) (Vs : List Nat)
    (pre Fi rest : List (List Bool)) (m : Nat)
    (hs : forall p, p < n -> strAt xs k p = some (putAll (allC M Sl Vs) (putFs Q0 W (pre ++ (Fi ++ rest)) g) p))
    (hg : forall w, MemN w Vs -> GapFrom M w 0 Sl) (hq : forall w, MemN w Vs -> M * (w + 1) <= Q0)
    (hw : AllW W (pre ++ (Fi ++ rest))) (hm : m < Fi.length)
    (hn : Q0 + (pre.length + m) * W + W <= n) :
    rdL xs k (Q0 + pre.length * W + m * W) W [] = nthL Fi m :=
  Found.Pnp1675.item_fld_read xs k n W g _ pre Fi rest Q0 m hs hw hm
    (fun p hp _ => hon_out M Q0 Sl Vs hg hq p hp) hn

end Found.Pnp1682

#print axioms Found.Pnp1682.hon_pd
#print axioms Found.Pnp1682.hon_out
#print axioms Found.Pnp1682.hon_ptr
#print axioms Found.Pnp1682.hon_item
