/-
  T330 piece 1768. found/Pnp1768 -- the frame of the induction over the goal block (route (a)-2,
  PNP_MAP note 91 progress 417, completeness step H6z-16): the contrapositive soundness proves the
  goal cells Qc j for all j < N + 1 by strong induction (bnd_ind, Pnp1765). At j, the goal cells of the
  blocks below make the skeleton H of y true on every block up to j (sk_step: j = 0 from the first
  part of the certificate, j = m + 1 from sk_ind of Pnp1767). So it suffices to show the goal cell at j
  from the true skeleton up to j (ind_frame); that step is the accepted honest cone check (chk_honC,
  Pnp1763).

  sk_step, ind_frame.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1767
import found.Pnp1765

namespace Found.Pnp1768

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

theorem sk_step (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat)
    (hsz : mw + b <= sz) (hb : 1 <= sz) (c : Cfg) (k : Nat) (hok : ProgOK mw xw p k) (d : V2)
    (N M B : Nat) (Acc : V2 -> Bool)
    (H : Nat -> List (Prod Nat Nat)) (J : Nat -> Bool) (g : Nat -> V2)
    (hB : forall j, (prH sz k H j).length * M <= B)
    (h0 : H 0 = skT mw xw p b sz c k 0)
    (hcone : forall j, j < N + 1 -> forall l, Up (prH sz k H) J j l -> Inc l -> l.length <= M) :
    forall j, j < N + 1 -> (forall j', j' < j -> (fun j => forall w, w.length <= B ->
        Cons d (prH sz k H) (F2 mw xw p b sz c k H) J g w -> CovW (prH sz k H) J w j ->
        Qc (F2 mw xw p b sz c k H) J g H Acc N j
          (valW d (prH sz k H) (F2 mw xw p b sz c k H) J g w j) (look (vw d J g w) (prH sz k H j))) j') ->
      forall u, u <= j -> H u = skT mw xw p b sz c k u
  | 0, _, _ => fun u hu => by
      cases u with
      | zero => exact h0
      | succ u => exact absurd hu (Nat.not_succ_le_zero u)
  | m + 1, hj, ih => Found.Pnp1767.sk_ind mw xw p b sz hsz hb c k hok d N M B m Acc (Nat.lt_of_succ_lt_succ hj) H J g hB h0
      (fun j hj' => hcone j (Nat.lt_trans hj' hj)) ih

theorem ind_frame (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat)
    (hsz : mw + b <= sz) (hb : 1 <= sz) (c : Cfg) (k : Nat) (hok : ProgOK mw xw p k) (d : V2)
    (N M B : Nat) (Acc : V2 -> Bool)
    (H : Nat -> List (Prod Nat Nat)) (J : Nat -> Bool) (g : Nat -> V2)
    (hB : forall j, (prH sz k H j).length * M <= B)
    (h0 : H 0 = skT mw xw p b sz c k 0)
    (hcone : forall j, j < N + 1 -> forall l, Up (prH sz k H) J j l -> Inc l -> l.length <= M)
    (hstep : forall j, j < N + 1 -> (forall u, u <= j -> H u = skT mw xw p b sz c k u) -> (fun j => forall w, w.length <= B ->
        Cons d (prH sz k H) (F2 mw xw p b sz c k H) J g w -> CovW (prH sz k H) J w j ->
        Qc (F2 mw xw p b sz c k H) J g H Acc N j
          (valW d (prH sz k H) (F2 mw xw p b sz c k H) J g w j) (look (vw d J g w) (prH sz k H j))) j) :
    forall j, j < N + 1 -> (fun j => forall w, w.length <= B ->
        Cons d (prH sz k H) (F2 mw xw p b sz c k H) J g w -> CovW (prH sz k H) J w j ->
        Qc (F2 mw xw p b sz c k H) J g H Acc N j
          (valW d (prH sz k H) (F2 mw xw p b sz c k H) J g w j) (look (vw d J g w) (prH sz k H j))) j :=
  Found.Pnp1765.bnd_ind (N + 1) _ (fun j hj ih =>
    hstep j hj (sk_step mw xw p b sz hsz hb c k hok d N M B Acc H J g hB h0 hcone j hj ih))

end Found.Pnp1768

#print axioms Found.Pnp1768.sk_step
#print axioms Found.Pnp1768.ind_frame
