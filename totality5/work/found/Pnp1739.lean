/-
  T330 piece 1739. found/Pnp1739 -- the honest pc table (route (a)-2, PNP_MAP note 91 progress 388,
  completeness step H6z-3b-3): the checker reads the pc of a predecessor value from the pc table,
  pcTab at node u (Pnp1502): the pc slot of node u read through bin Lp (T B). On the honest node layout
  whose pc cells are hpcV W PC (Pnp1717), for every node u of the layout with u and PC u below 2^W the
  table gives PC u (pc_tab_hon, through lay_read_pc of Pnp1706). With PC = PCt (Pnp1718) this is the
  capped pc after block u, the pc part of the true value of block u.

  pc_tab_hon.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1717
import found.Pnp1502

namespace Found.Pnp1739

set_option autoImplicit false
open Found.Pnp1717 (hpcV hpdV)

open Found.Pnp774 (strAt binV)
open Found.Pnp1179 (pw)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1385 (bitsW)
open Found.Pnp1653 (putFs)
open Found.Pnp1654 (putAll)
open Found.Pnp1679 (Lay allC MemN DistN)
open Found.Pnp1681 (GapFrom)
open Found.Pnp686 (bin)
open Found.Pnp676 (p2)
open Found.Pnp1698 (nodeLay)



theorem pc_tab_hon (xs : List (List Bool)) (k n W0 Q0 Lp s W B T : Nat) (g : Nat -> Bool) (Vs : List Nat)
    (Fall : List (List Bool)) (v1 v2 v3 v4 v5 v6 : Nat -> Nat -> List Bool) (PC : Nat -> Nat) (u : Nat)
    (hs : forall q, q < n -> strAt xs k q =
      some (putAll (allC (p2 Lp) (nodeLay s W B T v1 v2 v3 v4 v5 v6 (hpcV W PC) (hpdV W)) Vs) (putFs Q0 W0 Fall g) q))
    (hd : DistN Vs) (hg : forall w, MemN w Vs -> GapFrom (p2 Lp) w 0 (nodeLay s W B T v1 v2 v3 v4 v5 v6 (hpcV W PC) (hpdV W)))
    (hu : u < pw 2 W) (hv0 : MemN u Vs) (hPC : PC u < pw 2 W) (ho : T * B + W < p2 Lp)
    (hN : forall (x : List Bool) (o : Nat), MemN (binV x) Vs -> o < p2 Lp -> o + p2 Lp * binV x + W <= n) :
    Found.Pnp1502.pcTab xs k W (bin Lp (T * B)) u = PC u := by
  have b0 : binV (bitsW W u) = u := Found.Pnp1385.binV_bitsW W _ hu
  have m0 : MemN (binV (bitsW W u)) Vs := by rw [b0]; exact hv0
  have bnd := fun (x : List Bool) (hx : MemN (binV x) Vs) (o : Nat) (ho' : o < p2 Lp) (f : List Bool) (hf : f.length = W) =>
    (show binV (rA (bin Lp o) x) + f.length <= n by
      rw [Found.Pnp1708.ptr_at Lp o x ho', hf]; exact hN x o hx ho')
  have ho0 : T * B < p2 Lp := Nat.lt_of_le_of_lt (Nat.le_add_right _ W) ho
  obtain ⟨c1, _⟩ := Found.Pnp1706.lay_read_pc xs k n W0 Q0 Lp s W B T g Vs Fall (bitsW W u) v1 v2 v3 v4 v5 v6 (hpcV W PC) (hpdV W) hs hd hg m0 ho
      (bnd _ m0 _ ho0 _ (Found.Pnp1385.len_bitsW W _)) (bnd _ m0 _ ho _ (Found.Pnp1385.len_bitsW W _))
  unfold Found.Pnp1706.RdOk at c1
  have l3 : (hpcV W PC (binV (bitsW W u))).length = W := Found.Pnp1385.len_bitsW W _
  rw [l3] at c1
  show binV (rdL xs k (binV (rA (bin Lp (T * B)) (bitsW W u))) W []) = PC u
  rw [c1]
  show binV (bitsW W (PC (binV (bitsW W u)))) = PC u
  rw [b0]
  exact Found.Pnp1385.binV_bitsW W _ hPC

end Found.Pnp1739

#print axioms Found.Pnp1739.pc_tab_hon
