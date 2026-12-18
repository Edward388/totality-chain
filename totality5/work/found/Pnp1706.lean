/-
  T330 piece 1706. found/Pnp1706 -- reads of the honest node layout (route (a)-2, PNP_MAP note 91
  progress 355, completeness step H6s-7g): on the honest string whose pointer cells are laid out by
  nodeLay (Pnp1698) at every node of Vs, the six slots of register r and the pc and predecessor slots
  are read through the slot constants bin Lp o (Pnp1699) of their offsets o: register r has its slots
  at r B, r B + s, r B + s + W, ..., r B + s + 4 W and the pc and predecessor at T B and T B + W
  (lay_read_reg gives the six reads for r < T, lay_read_pc the two others). Each is hon_bin with the
  slot membership of node_elem_reg / node_elem_pc and six_elem (Pnp1697).

  RdOk, lay_read_reg, lay_read_pc.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1698
import found.Pnp1699

namespace Found.Pnp1706

set_option autoImplicit false

open Found.Pnp774 (strAt binV)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1653 (putFs)
open Found.Pnp1654 (putAll)
open Found.Pnp1679 (Lay allC MemN DistN ElemD)
open Found.Pnp1681 (GapFrom)
open Found.Pnp686 (bin)
open Found.Pnp676 (p2)
open Found.Pnp1698 (nodeLay)

/-- One read through a slot constant: the cell of slot (o, f) at node binV jv. -/
def RdOk (xs : List (List Bool)) (k Lp o : Nat) (jv : List Bool) (f : Nat -> List Bool) : Prop :=
  rdL xs k (binV (rA (bin Lp o) jv)) (f (binV jv)).length [] = f (binV jv)

theorem lay_read_reg (xs : List (List Bool)) (k n W0 Q0 Lp s W B T r : Nat) (g : Nat -> Bool) (Vs : List Nat)
    (Fall : List (List Bool)) (jv : List Bool) (v1 v2 v3 v4 v5 v6 : Nat -> Nat -> List Bool) (vpc vpd : Nat -> List Bool)
    (hs : forall p, p < n -> strAt xs k p =
      some (putAll (allC (p2 Lp) (nodeLay s W B T v1 v2 v3 v4 v5 v6 vpc vpd) Vs) (putFs Q0 W0 Fall g) p))
    (hd : DistN Vs) (hg : forall w, MemN w Vs -> GapFrom (p2 Lp) w 0 (nodeLay s W B T v1 v2 v3 v4 v5 v6 vpc vpd))
    (hv : MemN (binV jv) Vs) (hr : r < T) (ho : r * B + s + W + W + W + W < p2 Lp)
    (n1 : binV (rA (bin Lp (r * B)) jv) + (v1 r (binV jv)).length <= n)
    (n2 : binV (rA (bin Lp (r * B + s)) jv) + (v2 r (binV jv)).length <= n)
    (n3 : binV (rA (bin Lp (r * B + s + W)) jv) + (v3 r (binV jv)).length <= n)
    (n4 : binV (rA (bin Lp (r * B + s + W + W)) jv) + (v4 r (binV jv)).length <= n)
    (n5 : binV (rA (bin Lp (r * B + s + W + W + W)) jv) + (v5 r (binV jv)).length <= n)
    (n6 : binV (rA (bin Lp (r * B + s + W + W + W + W)) jv) + (v6 r (binV jv)).length <= n) :
    RdOk xs k Lp (r * B) jv (v1 r) /\ RdOk xs k Lp (r * B + s) jv (v2 r) /\ RdOk xs k Lp (r * B + s + W) jv (v3 r) /\
    RdOk xs k Lp (r * B + s + W + W) jv (v4 r) /\ RdOk xs k Lp (r * B + s + W + W + W) jv (v5 r) /\
    RdOk xs k Lp (r * B + s + W + W + W + W) jv (v6 r) := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := Found.Pnp1697.six_elem s W (r * B) (v1 r) (v2 r) (v3 r) (v4 r) (v5 r) (v6 r)
  have L := fun d (h : ElemD d (Found.Pnp1697.six s W (r * B) (v1 r) (v2 r) (v3 r) (v4 r) (v5 r) (v6 r))) =>
    Found.Pnp1698.node_elem_reg s W B T r v1 v2 v3 v4 v5 v6 vpc vpd d hr h
  have one := fun (o : Nat) (f : Nat -> List Bool) (hle : o <= r * B + s + W + W + W + W)
      (he : ElemD (o, f) (nodeLay s W B T v1 v2 v3 v4 v5 v6 vpc vpd))
      (hn : binV (rA (bin Lp o) jv) + (f (binV jv)).length <= n) =>
    (Found.Pnp1699.hon_bin xs k n W0 Q0 Lp o g _ Vs Fall jv f (Nat.lt_of_le_of_lt hle ho) hs hd hg he hv
      hn : RdOk xs k Lp o jv f)
  have a5 : r * B + s + W + W + W <= r * B + s + W + W + W + W := Nat.le_add_right _ _
  have a4 := Nat.le_trans (Nat.le_add_right (r * B + s + W + W) W) a5
  have a3 := Nat.le_trans (Nat.le_add_right (r * B + s + W) W) a4
  have a2 := Nat.le_trans (Nat.le_add_right (r * B + s) W) a3
  have a1 := Nat.le_trans (Nat.le_add_right (r * B) s) a2
  exact ⟨one _ _ a1 (L _ e1) n1, one _ _ a2 (L _ e2) n2, one _ _ a3 (L _ e3) n3, one _ _ a4 (L _ e4) n4,
    one _ _ a5 (L _ e5) n5, one _ _ (Nat.le_refl _) (L _ e6) n6⟩

theorem lay_read_pc (xs : List (List Bool)) (k n W0 Q0 Lp s W B T : Nat) (g : Nat -> Bool) (Vs : List Nat)
    (Fall : List (List Bool)) (jv : List Bool) (v1 v2 v3 v4 v5 v6 : Nat -> Nat -> List Bool) (vpc vpd : Nat -> List Bool)
    (hs : forall p, p < n -> strAt xs k p =
      some (putAll (allC (p2 Lp) (nodeLay s W B T v1 v2 v3 v4 v5 v6 vpc vpd) Vs) (putFs Q0 W0 Fall g) p))
    (hd : DistN Vs) (hg : forall w, MemN w Vs -> GapFrom (p2 Lp) w 0 (nodeLay s W B T v1 v2 v3 v4 v5 v6 vpc vpd))
    (hv : MemN (binV jv) Vs) (ho : T * B + W < p2 Lp)
    (n1 : binV (rA (bin Lp (T * B)) jv) + (vpc (binV jv)).length <= n)
    (n2 : binV (rA (bin Lp (T * B + W)) jv) + (vpd (binV jv)).length <= n) :
    RdOk xs k Lp (T * B) jv vpc /\ RdOk xs k Lp (T * B + W) jv vpd := by
  obtain ⟨e1, e2⟩ := Found.Pnp1698.node_elem_pc s W B T v1 v2 v3 v4 v5 v6 vpc vpd
  exact ⟨Found.Pnp1699.hon_bin xs k n W0 Q0 Lp _ g _ Vs Fall jv vpc
      (Nat.lt_of_le_of_lt (Nat.le_add_right _ W) ho) hs hd hg e1 hv n1,
    Found.Pnp1699.hon_bin xs k n W0 Q0 Lp _ g _ Vs Fall jv vpd ho hs hd hg e2 hv n2⟩

end Found.Pnp1706

#print axioms Found.Pnp1706.lay_read_reg
#print axioms Found.Pnp1706.lay_read_pc
