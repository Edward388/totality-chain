/-
  T330 piece 1753. found/Pnp1753 -- the checker's predecessor values read like the true ones (route
  (a)-2, PNP_MAP note 91 progress 402, completeness step H6z-7b): the checker's values of block j + 1 are
  mapFst (look (vw d J t w) L) over its predecessor list L = j :: L'. On a node u that is a J node or
  is in the witness list w, the witness value vw d J t w u is the table value t u (vw_tv, Pnp1479), when
  every entry of w carries the table value of its node. So if every node of L is covered, each table
  value reads like the true value G u on the lists below K, and the first node's table pc is the true
  pc, the checker's values read like look G L (hrd_of). A table value whose lists are the padded true
  lists of the node reads like the node's true value (node_rd, from val_rd_gLL of Pnp1743 and
  nthC_padV of Pnp1701).

  hrd_of, node_rd.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1744
import found.Pnp1479

namespace Found.Pnp1753

set_option autoImplicit false

open Found.Pnp690 (look)
open Found.Pnp731 (nthC)
open Found.Pnp743 (Val gLL)
open Found.Pnp752 (V2 mapFst)
open Found.Pnp1279 (lk vw)
open Found.Pnp1700 (padV)
open Found.Pnp1741 (ReadEq)
open Found.Pnp1742 (ValRd)

theorem hrd_of (K : Nat) (d : V2) (J : Nat -> Bool) (t : Nat -> V2) (w : List (Prod Nat V2)) (G : Nat -> Val)
    (j : Nat) (L' : List Nat) (hw : forall e, e ∈ w -> e.2 = t e.1)
    (hcov : forall u, u ∈ j :: L' -> J u = true \/ Exists fun a => lk w u = some a)
    (hval : forall u, u ∈ j :: L' -> ValRd K (t u).1 (G u))
    (h0 : (t j).1.1 = (G j).1) :
    ReadEq K (mapFst (look (vw d J t w) (j :: L'))) (look G (j :: L')) := by
  have e : forall u, u ∈ j :: L' -> vw d J t w u = t u := fun u hu => Found.Pnp1479.vw_tv d J t w hw u (hcov u hu)
  refine Found.Pnp1744.vals_read (vw d J t w) G K (j :: L') (fun u hu => ?_) ?_
  · rw [e u hu]; exact hval u hu
  · show (vw d J t w j).1.1 = (G j).1
    rw [e j (List.Mem.head _)]; exact h0

theorem node_rd (K nk h a b : Nat) (f g : Nat -> List (Option Bool)) (hk : K <= nk)
    (hf : forall r, r < K -> f r = padV h (g r)) : ValRd K (a, gLL f nk) (b, gLL g K) :=
  Found.Pnp1743.val_rd_gLL K nk a b f g hk (fun r i hr => by
    rw [hf r hr]; exact Found.Pnp1701.nthC_padV h (g r) i)

end Found.Pnp1753

#print axioms Found.Pnp1753.hrd_of
#print axioms Found.Pnp1753.node_rd
