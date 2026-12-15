/-
  T330 piece 1496. found/Pnp1496 -- the table value of a checked block is its F2 value (route
  (a)-2, PNP_MAP note 91 progress 124, design (A) of progress 123): the table value tv (Pnp1479) of
  node j + 1 is F2 (Pnp1261) of j + 1 exactly once its pc entry is the pc of the run, its skeleton
  entry is the normal form skN of the run, and every own cell is a padding of the output list of
  the run (out_F2 of Pnp1365) of the same length (tv_F2, by gLL_eq of Pnp1495). With the
  predecessor values of the cell Qc this is the first conjunct of Qc (Pnp1285) on a J block
  (qc_first); the length condition is the one the goal block check has to add.

  tv_F2, qc_first.
    * tv_F2, qc_first.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1495
import found.Pnp1479

namespace Found.Pnp1496

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns)
open Found.Pnp690 (look)
open Found.Pnp740 (nthP)
open Found.Pnp743 (gLL)
open Found.Pnp746 (winCfg)
open Found.Pnp750 (skN)
open Found.Pnp752 (V2 mapFst)
open Found.Pnp1237 (irunW)
open Found.Pnp1259 (outL)
open Found.Pnp1261 (F2)
open Found.Pnp1279 (vw)
open Found.Pnp1475 (PadO)
open Found.Pnp1479 (tvF tv)
open Found.Pnp1495 (gLL_eq)

/-- The table value of a block equals its F2 value under the pc, skeleton and cell checks. -/
theorem tv_F2 (xs : List (List Bool)) (k W nk : Nat) (Ps : Nat -> List Bool) (pcT : Nat -> Nat)
    (skT : Nat -> List (Prod Nat Nat)) (mw : Nat) (xw : List (List Bool)) (p : List IIns) (bb sz : Nat)
    (c : Cfg) (H : Nat -> List (Prod Nat Nat)) (j : Nat) (vals : List V2) (hk : nk = k)
    (hpc : pcT (j + 1) = (irunW mw xw p bb (winCfg c sz H (mapFst vals) (j + 1))).pc)
    (hsk : skT (j + 1) = skN sz (fun r => (nthP (H (j + 1)) r).1 +
      ((irunW mw xw p bb (winCfg c sz H (mapFst vals) (j + 1))).regs r).length) k)
    (hpad : forall r, r < k ->
      PadO (outL mw xw p bb sz c H (mapFst vals) (j + 1) r) (tvF xs k W Ps (j + 1) r))
    (hlen : forall r, r < k ->
      (outL mw xw p bb sz c H (mapFst vals) (j + 1) r).length = (tvF xs k W Ps (j + 1) r).length) :
    tv xs k W nk Ps pcT skT (j + 1) = F2 mw xw p bb sz c k H (j + 1) vals := by
  show ((pcT (j + 1), gLL (tvF xs k W Ps (j + 1)) nk), skT (j + 1)) =
    (((irunW mw xw p bb (winCfg c sz H (mapFst vals) (j + 1))).pc,
        gLL (fun r => outL mw xw p bb sz c H (mapFst vals) (j + 1) r) k),
      skN sz (fun r => (nthP (H (j + 1)) r).1 +
        ((irunW mw xw p bb (winCfg c sz H (mapFst vals) (j + 1))).regs r).length) k)
  rw [hk, hpc, hsk,
    gLL_eq (fun r => outL mw xw p bb sz c H (mapFst vals) (j + 1) r) (tvF xs k W Ps (j + 1)) k hpad hlen]

/-- The first conjunct of the cell Qc on a J block from the checks of that block. -/
theorem qc_first (xs : List (List Bool)) (k W nk : Nat) (Ps : Nat -> List Bool) (pcT : Nat -> Nat)
    (skT : Nat -> List (Prod Nat Nat)) (mw : Nat) (xw : List (List Bool)) (p : List IIns) (bb sz : Nat)
    (c : Cfg) (H : Nat -> List (Prod Nat Nat)) (d : V2) (J : Nat -> Bool) (pr : Nat -> List Nat)
    (w : List (Prod Nat V2)) (j : Nat) (hk : nk = k)
    (hpc : pcT (j + 1) = (irunW mw xw p bb (winCfg c sz H
      (mapFst (look (vw d J (tv xs k W nk Ps pcT skT) w) (pr (j + 1)))) (j + 1))).pc)
    (hsk : skT (j + 1) = skN sz (fun r => (nthP (H (j + 1)) r).1 +
      ((irunW mw xw p bb (winCfg c sz H
        (mapFst (look (vw d J (tv xs k W nk Ps pcT skT) w) (pr (j + 1)))) (j + 1))).regs r).length) k)
    (hpad : forall r, r < k ->
      PadO (outL mw xw p bb sz c H (mapFst (look (vw d J (tv xs k W nk Ps pcT skT) w) (pr (j + 1)))) (j + 1) r)
        (tvF xs k W Ps (j + 1) r))
    (hlen : forall r, r < k ->
      (outL mw xw p bb sz c H (mapFst (look (vw d J (tv xs k W nk Ps pcT skT) w) (pr (j + 1)))) (j + 1) r).length =
        (tvF xs k W Ps (j + 1) r).length) :
    J (j + 1) = true ->
      tv xs k W nk Ps pcT skT (j + 1) =
        F2 mw xw p bb sz c k H (j + 1) (look (vw d J (tv xs k W nk Ps pcT skT) w) (pr (j + 1))) :=
  fun _ => tv_F2 xs k W nk Ps pcT skT mw xw p bb sz c H j _ hk hpc hsk hpad hlen

end Found.Pnp1496

#print axioms Found.Pnp1496.tv_F2
#print axioms Found.Pnp1496.qc_first
