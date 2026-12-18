/-
  T330 piece 1717. found/Pnp1717 -- the honest pc and predecessor cells (route (a)-2, PNP_MAP note 91
  progress 366, completeness step H6t-2): the honest node layout puts at node w the pc cell bitsW W (PC w)
  and the predecessor cell bitsW W (w - 1) (hpcV, hpdV), for a pc function PC of the run. Read through
  the slot constants bin Lp (T B) and bin Lp (T B + W) (lay_read_pc, Pnp1706), the predecessor cell of
  node u + 1 reads bitsW W u (hypothesis hd of hon_item_full, Pnp1715), and the pc cells of nodes u and
  u + 1 read bitsW W (PC u) and bitsW W (PC (u + 1)) (the cells behind hpc and hE) (pc_cells).

  hpcV, hpdV, pc_cells.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1708

namespace Found.Pnp1717

set_option autoImplicit false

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

def hpcV (W : Nat) (PC : Nat -> Nat) (w : Nat) : List Bool := bitsW W (PC w)
def hpdV (W : Nat) (w : Nat) : List Bool := bitsW W (w - 1)

theorem pc_cells (xs : List (List Bool)) (k n W0 Q0 Lp s W B T : Nat) (g : Nat -> Bool) (Vs : List Nat)
    (Fall : List (List Bool)) (v1 v2 v3 v4 v5 v6 : Nat -> Nat -> List Bool) (PC : Nat -> Nat) (u : Nat)
    (hs : forall q, q < n -> strAt xs k q =
      some (putAll (allC (p2 Lp) (nodeLay s W B T v1 v2 v3 v4 v5 v6 (hpcV W PC) (hpdV W)) Vs) (putFs Q0 W0 Fall g) q))
    (hd : DistN Vs) (hg : forall w, MemN w Vs -> GapFrom (p2 Lp) w 0 (nodeLay s W B T v1 v2 v3 v4 v5 v6 (hpcV W PC) (hpdV W)))
    (hu : u + 1 < pw 2 W) (hv0 : MemN u Vs) (hv1 : MemN (u + 1) Vs) (ho : T * B + W < p2 Lp)
    (hN : forall (x : List Bool) (o : Nat), MemN (binV x) Vs -> o < p2 Lp -> o + p2 Lp * binV x + W <= n) :
    rdL xs k (binV (rA (bin Lp (T * B + W)) (bitsW W (u + 1)))) W [] = bitsW W u /\
    rdL xs k (binV (rA (bin Lp (T * B)) (bitsW W u))) W [] = bitsW W (PC u) /\
    rdL xs k (binV (rA (bin Lp (T * B)) (bitsW W (u + 1)))) W [] = bitsW W (PC (u + 1)) := by
  have b1 : binV (bitsW W (u + 1)) = u + 1 := Found.Pnp1385.binV_bitsW W _ hu
  have b0 : binV (bitsW W u) = u := Found.Pnp1385.binV_bitsW W _ (Nat.lt_of_succ_lt hu)
  have m1 : MemN (binV (bitsW W (u + 1))) Vs := by rw [b1]; exact hv1
  have m0 : MemN (binV (bitsW W u)) Vs := by rw [b0]; exact hv0
  have bnd := fun (x : List Bool) (hx : MemN (binV x) Vs) (o : Nat) (ho' : o < p2 Lp) (f : List Bool) (hf : f.length = W) =>
    (show binV (rA (bin Lp o) x) + f.length <= n by
      rw [Found.Pnp1708.ptr_at Lp o x ho', hf]; exact hN x o hx ho')
  have ho0 : T * B < p2 Lp := Nat.lt_of_le_of_lt (Nat.le_add_right _ W) ho
  have L := fun (x : List Bool) (hx : MemN (binV x) Vs) =>
    Found.Pnp1706.lay_read_pc xs k n W0 Q0 Lp s W B T g Vs Fall x v1 v2 v3 v4 v5 v6 (hpcV W PC) (hpdV W) hs hd hg hx ho
      (bnd x hx _ ho0 _ (Found.Pnp1385.len_bitsW W _)) (bnd x hx _ ho _ (Found.Pnp1385.len_bitsW W _))
  obtain ⟨a1, a2⟩ := L _ m1
  obtain ⟨c1, _⟩ := L _ m0
  unfold Found.Pnp1706.RdOk at a1 a2 c1
  have l1 : (hpcV W PC (binV (bitsW W (u + 1)))).length = W := Found.Pnp1385.len_bitsW W _
  have l2 : (hpdV W (binV (bitsW W (u + 1)))).length = W := Found.Pnp1385.len_bitsW W _
  have l3 : (hpcV W PC (binV (bitsW W u))).length = W := Found.Pnp1385.len_bitsW W _
  rw [l1] at a1; rw [l2] at a2; rw [l3] at c1
  refine ⟨?_, ?_, ?_⟩
  · rw [a2]; show bitsW W (binV (bitsW W (u + 1)) - 1) = bitsW W u; rw [b1]; rfl
  · rw [c1]; show bitsW W (PC (binV (bitsW W u))) = _; rw [b0]
  · rw [a1]; show bitsW W (PC (binV (bitsW W (u + 1)))) = _; rw [b1]

end Found.Pnp1717

#print axioms Found.Pnp1717.pc_cells
