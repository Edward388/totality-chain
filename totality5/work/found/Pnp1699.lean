/-
  T330 piece 1699. found/Pnp1699 -- slot constants as binary offsets (route (a)-2, PNP_MAP note 91
  progress 348, completeness step H6s-6): the checker's slot constants are bit lists ps of one length
  Lp; a pointer rA ps jv sits at val ps + 2^Lp binV jv (cPos, Pnp1415). Taking ps = bin Lp o (Pnp686)
  for the offset o < 2^Lp of the slot in the honest node layout gives val ps = o and |ps| = Lp. So a
  slot (o, f) of the layout is read through the pointer rA (bin Lp o) jv as f (binV jv) on the honest
  string (hon_bin, from hon_ptr Pnp1682).

  hon_bin.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1682
import found.Pnp686

namespace Found.Pnp1699

set_option autoImplicit false

open Found.Pnp774 (strAt binV)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1653 (putFs)
open Found.Pnp1654 (putAll)
open Found.Pnp1679 (Lay allC MemN DistN ElemD)
open Found.Pnp1681 (GapFrom)
open Found.Pnp686 (bin len_bin val_bin)
open Found.Pnp676 (p2 val)

/-- A slot at offset o is read through the pointer made of bin Lp o. -/
theorem hon_bin (xs : List (List Bool)) (k n W Q0 Lp o : Nat) (g : Nat -> Bool) (Sl : Lay) (Vs : List Nat)
    (Fall : List (List Bool)) (jv : List Bool) (f : Nat -> List Bool) (ho : o < p2 Lp)
    (hs : forall p, p < n -> strAt xs k p = some (putAll (allC (p2 Lp) Sl Vs) (putFs Q0 W Fall g) p))
    (hd : DistN Vs) (hg : forall w, MemN w Vs -> GapFrom (p2 Lp) w 0 Sl)
    (hl : ElemD (o, f) Sl) (hv : MemN (binV jv) Vs)
    (hn : binV (rA (bin Lp o) jv) + (f (binV jv)).length <= n) :
    rdL xs k (binV (rA (bin Lp o) jv)) (f (binV jv)).length [] = f (binV jv) := by
  have e1 : (bin Lp o).length = Lp := len_bin Lp o
  have e2 : val (bin Lp o) = o := val_bin Lp o ho
  apply Found.Pnp1682.hon_ptr xs k n W Q0 g Sl Vs Fall (bin Lp o) jv f
  · rw [e1]; exact hs
  · exact hd
  · rw [e1]; exact hg
  · rw [e2]; exact hl
  · exact hv
  · exact hn

end Found.Pnp1699

#print axioms Found.Pnp1699.hon_bin
