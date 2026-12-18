/-
  T330 piece 1614. found/Pnp1614 -- the block cell does not depend on the consistent list (route (a)-2,
  PNP_MAP note 91 progress 254): when every predecessor is below its node (hpr), two consistent lists
  w and w' (Cons, Pnp1279) that both cover block j (CovW) give the same block value valW and the same
  predecessor values at j (valW_eq, look_eq of Pnp1283: both are the canonical values uJ). So the
  block cell Qc (Pnp1285) on w holds iff it holds on w' (qc_swap). The cell of ppst_acc (Pnp1553) for
  an arbitrary consistent covering w is thus the cell for one consistent covering list chosen by the
  checker, such as the recursive value list over the checked item blocks (wRec, cons_c1 of Pnp1474).

  qc_swap.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1283
import found.Pnp1285

namespace Found.Pnp1614

open Found.Pnp690 (look)
open Found.Pnp752 (V2)
open Found.Pnp1279 (vw Cons CovW)
open Found.Pnp1283 (valW valW_eq look_eq)
open Found.Pnp1285 (Qc)

theorem qc_swap (d : V2) (pr : Nat -> List Nat) (F : Nat -> List V2 -> V2) (J : Nat -> Bool) (g : Nat -> V2)
    (H : Nat -> List (Prod Nat Nat)) (Acc : V2 -> Bool) (N j : Nat)
    (hpr : forall j i, i ∈ pr j -> i < j) (w w' : List (Prod Nat V2))
    (hc : Cons d pr F J g w) (hv : CovW pr J w j) (hc' : Cons d pr F J g w') (hv' : CovW pr J w' j) :
    Qc F J g H Acc N j (valW d pr F J g w j) (look (vw d J g w) (pr j)) <->
      Qc F J g H Acc N j (valW d pr F J g w' j) (look (vw d J g w') (pr j)) := by
  rw [valW_eq d pr F J g hpr w hc j hv, look_eq d pr F J g hpr w hc j hv,
    valW_eq d pr F J g hpr w' hc' j hv', look_eq d pr F J g hpr w' hc' j hv']

end Found.Pnp1614

#print axioms Found.Pnp1614.qc_swap
