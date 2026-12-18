/-
  T330 piece 1615. found/Pnp1615 -- the cell of an arbitrary consistent list from the checked item
  list (route (a)-2, PNP_MAP note 91 progress 255): let blk list the checked item nodes, t the table
  values, wRec the recursive value list over blk (Pnp1472) and wOf the table value list over blk
  (Pnp1466). If wRec is consistent and covers block j, the recursive item values agree with the
  table values up to padding (PadV, as pad_c1G of Pnp1613 gives), and the block cell Qc holds on the
  table value list (as goal_c2F of Pnp1611 gives), then the cell holds on every consistent list w that
  covers j: qc_wrec (Pnp1493) moves the cell from wOf to wRec, and qc_swap (Pnp1614) from wRec to w.

  cell_any.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1493
import found.Pnp1614

namespace Found.Pnp1615

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns)
open Found.Pnp690 (look)
open Found.Pnp752 (V2)
open Found.Pnp1261 (F2)
open Found.Pnp1279 (vw Cons CovW)
open Found.Pnp1283 (valW)
open Found.Pnp1285 (Qc)
open Found.Pnp1466 (wOf)
open Found.Pnp1472 (wRec vR)
open Found.Pnp1475 (PadV)

theorem cell_any (d : V2) (pr : Nat -> List Nat) (J : Nat -> Bool) (t : Nat -> V2) (blk : Nat -> Nat)
    (mw : Nat) (xw : List (List Bool)) (p : List IIns) (bb sz : Nat) (c : Cfg) (k : Nat)
    (H : Nat -> List (Prod Nat Nat)) (n : Nat) (Acc : V2 -> Bool) (N j : Nat)
    (hpr : forall j i, i ∈ pr j -> i < j)
    (hp : forall i, i < n -> PadV (vR d pr (F2 mw xw p bb sz c k H) J t blk i).1 (t (blk i)).1)
    (hcR : Cons d pr (F2 mw xw p bb sz c k H) J t (wRec d pr (F2 mw xw p bb sz c k H) J t blk n))
    (hvR : CovW pr J (wRec d pr (F2 mw xw p bb sz c k H) J t blk n) j)
    (hq : Qc (F2 mw xw p bb sz c k H) J t H Acc N j
      (valW d pr (F2 mw xw p bb sz c k H) J t (wOf blk (fun i => t (blk i)) n) j)
      (look (vw d J t (wOf blk (fun i => t (blk i)) n)) (pr j)))
    (w : List (Prod Nat V2)) (hc : Cons d pr (F2 mw xw p bb sz c k H) J t w) (hv : CovW pr J w j) :
    Qc (F2 mw xw p bb sz c k H) J t H Acc N j (valW d pr (F2 mw xw p bb sz c k H) J t w j)
      (look (vw d J t w) (pr j)) :=
  (Found.Pnp1614.qc_swap d pr (F2 mw xw p bb sz c k H) J t H Acc N j hpr w
      (wRec d pr (F2 mw xw p bb sz c k H) J t blk n) hc hv hcR hvR).2
    ((Found.Pnp1493.qc_wrec d pr J t blk mw xw p bb sz c k H n hp Acc N j).2 hq)

end Found.Pnp1615

#print axioms Found.Pnp1615.cell_any
