/-
  T330 piece 1770. found/Pnp1770 -- all goal cells from block 0 and the later blocks (route (a)-2,
  PNP_MAP note 91 progress 420, completeness step H6z-17c): the induction step of ind_frameP (Pnp1769)
  splits at j = 0: the goal cell of block 0 has no predecessors and is checked apart (the block-0
  component H7 of the checker, PNP_MAP note 91 progress 419), and the goal cell of a block m + 1 comes
  from the accepted honest cone check with the skeleton true up to m + 1 (chk_honC, Pnp1763) (qc_all).

  qc_all.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1769

namespace Found.Pnp1770

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns)
open Found.Pnp690 (look)
open Found.Pnp755 (uJ)
open Found.Pnp741 (prH prH_lt)
open Found.Pnp752 (V2)
open Found.Pnp1254 (skT)
open Found.Pnp1256 (ProgOK)
open Found.Pnp1261 (F2 v2)
open Found.Pnp1279 (vw Cons CovW)
open Found.Pnp1282 (Up Inc)
open Found.Pnp1283 (valW chk_iff)
open Found.Pnp1285 (Qc)
open Found.Pnp1287 (prP tp)
open Found.Pnp1286 (LCk)

theorem qc_all (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat)
    (hsz : mw + b <= sz) (hb : 1 <= sz) (c : Cfg) (k : Nat) (hok : ProgOK mw xw p k) (d : V2)
    (N M B : Nat) (Acc : V2 -> Bool)
    (H : Nat -> List (Prod Nat Nat)) (J : Nat -> Bool) (g : Nat -> V2) (C : Nat -> Nat -> Nat -> Prod Bool Nat)
    (hall : forall j r e w', r < k -> e < 2 -> LCk (tp sz H r e (j + 1)) (j + 1) (C (j + 1) r e).1 (C (j + 1) r e).2 w')
    (hB : forall j, (prH sz k H j).length * M <= B)
    (h0 : H 0 = skT mw xw p b sz c k 0)
    (hcone : forall j, j < N + 1 -> forall l, Up (prP k C) J j l -> Inc l -> l.length <= M)
    (hz : (fun j => forall w, w.length <= B ->
        Cons d (prP k C) (F2 mw xw p b sz c k H) J g w -> CovW (prP k C) J w j ->
        Qc (F2 mw xw p b sz c k H) J g H Acc N j
          (valW d (prP k C) (F2 mw xw p b sz c k H) J g w j) (look (vw d J g w) ((prP k C) j))) 0)
    (hs : forall m, m + 1 < N + 1 -> (forall u, u <= m + 1 -> H u = skT mw xw p b sz c k u) -> (fun j => forall w, w.length <= B ->
        Cons d (prP k C) (F2 mw xw p b sz c k H) J g w -> CovW (prP k C) J w j ->
        Qc (F2 mw xw p b sz c k H) J g H Acc N j
          (valW d (prP k C) (F2 mw xw p b sz c k H) J g w j) (look (vw d J g w) ((prP k C) j))) (m + 1)) :
    forall j, j < N + 1 -> (fun j => forall w, w.length <= B ->
        Cons d (prP k C) (F2 mw xw p b sz c k H) J g w -> CovW (prP k C) J w j ->
        Qc (F2 mw xw p b sz c k H) J g H Acc N j
          (valW d (prP k C) (F2 mw xw p b sz c k H) J g w j) (look (vw d J g w) ((prP k C) j))) j :=
  Found.Pnp1769.ind_frameP mw xw p b sz hsz hb c k hok d N M B Acc H J g C hall hB h0 hcone (fun j hj hsk => match j, hj, hsk with
      | 0, _, _ => hz
      | m + 1, hj, hsk => hs m hj hsk)

end Found.Pnp1770

#print axioms Found.Pnp1770.qc_all
