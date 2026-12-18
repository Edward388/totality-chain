/-
  T330 piece 1698. found/Pnp1698 -- the whole honest node layout (route (a)-2, PNP_MAP note 91 progress
  347, completeness step H6s-5): nodeLay puts the six-slot blocks (Pnp1697) of registers 0, ..., T - 1
  at r B and then the pc cell and the predecessor cell (width W) at T B and T B + W. With
  s + 5 W <= B, the widths of the values and T B + 2 W <= M the layout is ordered from 0 (node_gap),
  so with allC_pd (Pnp1679, through hon_pd Pnp1682) its cells over all nodes are pairwise disjoint;
  every slot named by the checker is a slot of the layout (node_elem_reg, node_elem_pc).

  nodeLay, blk_fit, node_gap, node_elem_reg, node_elem_pc.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1697

namespace Found.Pnp1698

set_option autoImplicit false

open Found.Pnp1679 (Lay ElemD)
open Found.Pnp1681 (GapFrom)
open Found.Pnp1696 (blks)
open Found.Pnp1697 (six)

/-- The honest node layout. -/
def nodeLay (s W B T : Nat) (v1 v2 v3 v4 v5 v6 : Nat -> Nat -> List Bool) (vpc vpd : Nat -> List Bool) : Lay :=
  blks (fun r => six s W (r * B) (v1 r) (v2 r) (v3 r) (v4 r) (v5 r) (v6 r)) 0 T ++ [(T * B, vpc), (T * B + W, vpd)]

theorem blk_fit (s W B r : Nat) (hB : s + W + W + W + W + W <= B) :
    r * B + s + W + W + W + W + W <= (r + 1) * B := by
  have e : r * B + s + W + W + W + W + W = r * B + (s + W + W + W + W + W) := by lib_nat
  rw [e, Nat.succ_mul]
  exact Nat.add_le_add_left hB _

theorem node_gap (s W B T M w : Nat) (v1 v2 v3 v4 v5 v6 : Nat -> Nat -> List Bool) (vpc vpd : Nat -> List Bool)
    (hB : s + W + W + W + W + W <= B)
    (h1 : forall r, (v1 r w).length = s) (h2 : forall r, (v2 r w).length = W) (h3 : forall r, (v3 r w).length = W)
    (h4 : forall r, (v4 r w).length = W) (h5 : forall r, (v5 r w).length = W) (h6 : forall r, (v6 r w).length = W)
    (hpc : (vpc w).length = W) (hpd : (vpd w).length = W) (hM : T * B + W + W <= M) :
    GapFrom M w 0 (nodeLay s W B T v1 v2 v3 v4 v5 v6 vpc vpd) := by
  apply Found.Pnp1695.gap_app M (T * B) w _ _ 0
  · apply Found.Pnp1696.blks_gap w (fun r => r * B) _ ?_ T 0 (T * B) 0 (Nat.zero_le _)
      (by rw [Nat.zero_add]; exact Nat.le_refl _)
    intro r
    exact Found.Pnp1697.six_gap s W (r * B) ((r + 1) * B) w (r * B) _ _ _ _ _ _ (h1 r) (h2 r) (h3 r) (h4 r) (h5 r) (h6 r)
      (Nat.le_refl _) (blk_fit s W B r hB)
  · exact ⟨Nat.le_refl _, Found.Pnp1697.wle _ W _ hpc, Nat.le_trans (Found.Pnp1697.wle _ W _ hpd) hM⟩

theorem node_elem_reg (s W B T r : Nat) (v1 v2 v3 v4 v5 v6 : Nat -> Nat -> List Bool) (vpc vpd : Nat -> List Bool)
    (d : Prod Nat (Nat -> List Bool)) (hr : r < T)
    (hd : ElemD d (six s W (r * B) (v1 r) (v2 r) (v3 r) (v4 r) (v5 r) (v6 r))) :
    ElemD d (nodeLay s W B T v1 v2 v3 v4 v5 v6 vpc vpd) :=
  Found.Pnp1695.elemD_app_l d _ _
    (Found.Pnp1696.blks_elem _ d T 0 r (Nat.zero_le _) (by rw [Nat.zero_add]; exact hr) hd)

theorem node_elem_pc (s W B T : Nat) (v1 v2 v3 v4 v5 v6 : Nat -> Nat -> List Bool) (vpc vpd : Nat -> List Bool) :
    ElemD (T * B, vpc) (nodeLay s W B T v1 v2 v3 v4 v5 v6 vpc vpd) /\
    ElemD (T * B + W, vpd) (nodeLay s W B T v1 v2 v3 v4 v5 v6 vpc vpd) :=
  ⟨Found.Pnp1695.elemD_app_r _ _ _ (Or.inl rfl), Found.Pnp1695.elemD_app_r _ _ _ (Or.inr (Or.inl rfl))⟩

end Found.Pnp1698

#print axioms Found.Pnp1698.blk_fit
#print axioms Found.Pnp1698.node_gap
#print axioms Found.Pnp1698.node_elem_reg
#print axioms Found.Pnp1698.node_elem_pc
