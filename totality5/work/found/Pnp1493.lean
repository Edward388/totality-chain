/-
  T330 piece 1493. found/Pnp1493 -- the goal block cell of the certificate (route (a)-2, PNP_MAP
  note 91 progress 120): the recursive witness list wRec (Pnp1472) and the table value list
  wOf blk (tv o blk) n (Pnp1479) give the same predecessor values up to padding once the values of
  the items agree up to padding (Pnp1492.pad_all), so vw agrees entry by entry (vw_wrec), the
  predecessor value lists agree as PadVs (look_wrec), F2 cannot tell them apart (F2_pad of
  Pnp1475), hence the value of every node is the same for the two lists (valW_wrec) and the goal
  block cell Qc (Pnp1285) holds for one list exactly when it holds for the other (qc_wrec).
  This is the step that lets the soundness side read the cell off the witness values.

  vw_wrec, look_wrec, f2_wrec, valW_wrec, qc_wrec.
    * vw_wrec, look_wrec, f2_wrec, valW_wrec, qc_wrec.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1492
import found.Pnp1285

namespace Found.Pnp1493

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns)
open Found.Pnp690 (look)
open Found.Pnp752 (V2 mapFst)
open Found.Pnp1261 (F2)
open Found.Pnp1279 (vw)
open Found.Pnp1283 (valW)
open Found.Pnp1285 (Qc)
open Found.Pnp1466 (wOf)
open Found.Pnp1472 (wRec vR wrec_wOf)
open Found.Pnp1475 (PadV PadVs F2_pad)
open Found.Pnp1476 (lk_rel vw_pad look_pad)

variable (d : V2) (pr : Nat -> List Nat) (F : Nat -> List V2 -> V2) (J : Nat -> Bool)
  (t : Nat -> V2) (blk : Nat -> Nat)

/-- Looking a node up in the recursive list and in the table value list gives values that
agree up to padding. -/
theorem vw_wrec (n : Nat)
    (hp : forall i, i < n -> PadV (vR d pr F J t blk i).1 (t (blk i)).1) (u : Nat) :
    PadV (vw d J t (wRec d pr F J t blk n) u).1
      (vw d J t (wOf blk (fun i => t (blk i)) n) u).1 := by
  rw [wrec_wOf d pr F J t blk n]
  exact vw_pad d J t _ _ u
    (lk_rel (fun x y => PadV x.1 y.1) blk (vR d pr F J t blk) (fun i => t (blk i)) u n hp)

/-- The predecessor value lists of a node agree up to padding. -/
theorem look_wrec (n : Nat)
    (hp : forall i, i < n -> PadV (vR d pr F J t blk i).1 (t (blk i)).1) (l : List Nat) :
    PadVs (mapFst (look (vw d J t (wRec d pr F J t blk n)) l))
      (mapFst (look (vw d J t (wOf blk (fun i => t (blk i)) n)) l)) :=
  look_pad _ _ l (fun u _ => vw_wrec d pr F J t blk n hp u)

/-- F2 gives the same value on the two predecessor lists. -/
theorem f2_wrec (mw : Nat) (xw : List (List Bool)) (p : List IIns) (bb sz : Nat) (c : Cfg) (k : Nat)
    (H : Nat -> List (Prod Nat Nat)) (n : Nat)
    (hp : forall i, i < n ->
      PadV (vR d pr (F2 mw xw p bb sz c k H) J t blk i).1 (t (blk i)).1) (j : Nat) (l : List Nat) :
    F2 mw xw p bb sz c k H j (look (vw d J t (wRec d pr (F2 mw xw p bb sz c k H) J t blk n)) l) =
      F2 mw xw p bb sz c k H j (look (vw d J t (wOf blk (fun i => t (blk i)) n)) l) :=
  F2_pad mw xw p bb sz c k H j _ _
    (look_wrec d pr (F2 mw xw p bb sz c k H) J t blk n hp l)

/-- The value of every node is the same for the two lists. -/
theorem valW_wrec (mw : Nat) (xw : List (List Bool)) (p : List IIns) (bb sz : Nat) (c : Cfg) (k : Nat)
    (H : Nat -> List (Prod Nat Nat)) (n : Nat)
    (hp : forall i, i < n ->
      PadV (vR d pr (F2 mw xw p bb sz c k H) J t blk i).1 (t (blk i)).1) (j : Nat) :
    valW d pr (F2 mw xw p bb sz c k H) J t (wRec d pr (F2 mw xw p bb sz c k H) J t blk n) j =
      valW d pr (F2 mw xw p bb sz c k H) J t (wOf blk (fun i => t (blk i)) n) j := by
  show (match J j with
      | true => t j
      | false => F2 mw xw p bb sz c k H j
          (look (vw d J t (wRec d pr (F2 mw xw p bb sz c k H) J t blk n)) (pr j))) =
    (match J j with
      | true => t j
      | false => F2 mw xw p bb sz c k H j
          (look (vw d J t (wOf blk (fun i => t (blk i)) n)) (pr j)))
  cases J j with
  | true => rfl
  | false => exact f2_wrec d pr J t blk mw xw p bb sz c k H n hp j (pr j)

/-- The goal block cell holds for the recursive list exactly when it holds for the table value
list. -/
theorem qc_wrec (mw : Nat) (xw : List (List Bool)) (p : List IIns) (bb sz : Nat) (c : Cfg) (k : Nat)
    (H : Nat -> List (Prod Nat Nat)) (n : Nat)
    (hp : forall i, i < n ->
      PadV (vR d pr (F2 mw xw p bb sz c k H) J t blk i).1 (t (blk i)).1)
    (Acc : V2 -> Bool) (N j : Nat) :
    Qc (F2 mw xw p bb sz c k H) J t H Acc N j
        (valW d pr (F2 mw xw p bb sz c k H) J t (wRec d pr (F2 mw xw p bb sz c k H) J t blk n) j)
        (look (vw d J t (wRec d pr (F2 mw xw p bb sz c k H) J t blk n)) (pr j)) <->
      Qc (F2 mw xw p bb sz c k H) J t H Acc N j
        (valW d pr (F2 mw xw p bb sz c k H) J t (wOf blk (fun i => t (blk i)) n) j)
        (look (vw d J t (wOf blk (fun i => t (blk i)) n)) (pr j)) := by
  have hv := valW_wrec d pr J t blk mw xw p bb sz c k H n hp j
  have hf := f2_wrec d pr J t blk mw xw p bb sz c k H n hp j (pr j)
  refine Iff.intro (fun h => ⟨fun hj => ?_, fun hl => ?_, fun he => ?_⟩) (fun h => ⟨fun hj => ?_, fun hl => ?_, fun he => ?_⟩)
  · exact (h.1 hj).trans hf
  · exact (h.2.1 hl).trans (congrArg (fun v => v.2) hv)
  · exact (congrArg Acc hv).symm.trans (h.2.2 he)
  · exact (h.1 hj).trans hf.symm
  · exact (h.2.1 hl).trans (congrArg (fun v => v.2) hv.symm)
  · exact (congrArg Acc hv).trans (h.2.2 he)

end Found.Pnp1493

#print axioms Found.Pnp1493.vw_wrec
#print axioms Found.Pnp1493.look_wrec
#print axioms Found.Pnp1493.f2_wrec
#print axioms Found.Pnp1493.valW_wrec
#print axioms Found.Pnp1493.qc_wrec
