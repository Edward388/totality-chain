/-
  T330 piece 1790. found/Pnp1790 -- the induction frame with table facts (route (a)-2, PNP_MAP note
  91 progress 445, completeness step H9d1c): the item checks of a block read the table cells of the
  nodes below it, which the goal checks of those nodes have validated. So the induction over the goal
  block carries, with the goal cell Qc j, a table fact T j of node j (its own cells valid and decoding
  to the block output, its pc cell the block pc). As in ind_frame (Pnp1768) the goal cells below make
  the skeleton true up to j (sk_step); now the step also gets the table facts of every node below j
  (ind_frameT).

  ind_frameT.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1768

namespace Found.Pnp1790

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

theorem ind_frameT (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat)
    (hsz : mw + b <= sz) (hb : 1 <= sz) (c : Cfg) (k : Nat) (hok : ProgOK mw xw p k) (d : V2)
    (N M B : Nat) (Acc : V2 -> Bool)
    (H : Nat -> List (Prod Nat Nat)) (J : Nat -> Bool) (g : Nat -> V2)
    (hB : forall j, (prH sz k H j).length * M <= B)
    (h0 : H 0 = skT mw xw p b sz c k 0)
    (hcone : forall j, j < N + 1 -> forall l, Up (prH sz k H) J j l -> Inc l -> l.length <= M)
    (T : Nat -> Prop)
    (hstep : forall j, j < N + 1 -> (forall u, u <= j -> H u = skT mw xw p b sz c k u) ->
      (forall u, u < j -> T u) -> (fun j => forall w, w.length <= B ->
        Cons d (prH sz k H) (F2 mw xw p b sz c k H) J g w -> CovW (prH sz k H) J w j ->
        Qc (F2 mw xw p b sz c k H) J g H Acc N j
          (valW d (prH sz k H) (F2 mw xw p b sz c k H) J g w j) (look (vw d J g w) (prH sz k H j))) j /\ T j) :
    forall j, j < N + 1 -> (fun j => forall w, w.length <= B ->
        Cons d (prH sz k H) (F2 mw xw p b sz c k H) J g w -> CovW (prH sz k H) J w j ->
        Qc (F2 mw xw p b sz c k H) J g H Acc N j
          (valW d (prH sz k H) (F2 mw xw p b sz c k H) J g w j) (look (vw d J g w) (prH sz k H j))) j /\ T j :=
  Found.Pnp1765.bnd_ind (N + 1) _ (fun j hj ih =>
    hstep j hj (Found.Pnp1768.sk_step mw xw p b sz hsz hb c k hok d N M B Acc H J g hB h0 hcone j hj
      (fun j' hj' => (ih j' hj').1)) (fun u hu => (ih u hu).2))

end Found.Pnp1790

#print axioms Found.Pnp1790.ind_frameT
