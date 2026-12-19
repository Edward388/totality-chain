/-
  T330 piece 1915. found/Pnp1915 -- the bounded frame split at node 0 (route (a)-2, PNP_MAP note 91
  progress 585, completeness step H9d1e25-10k): the bounded induction frame ind_frameTB (Pnp1908) with
  its step given separately at node 0 (h0step: the step form and the table fact at 0, from the node-0
  cells) and at nodes j + 1 (hsucc: from the true skeleton up to j + 1 and the table facts below j + 1,
  the form chk_stepZ of Pnp1914 concludes). It concludes the step form and the table fact at every
  node up to N (frame_Y) and, through sk_indB (Pnp1908), that the skeleton is the true one up to N
  (frame_sk).

  frame_Y, frame_sk.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1908

namespace Found.Pnp1915

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns)
open Found.Pnp690 (look)
open Found.Pnp741 (prH)
open Found.Pnp752 (V2)
open Found.Pnp1254 (skT)
open Found.Pnp1256 (ProgOK)
open Found.Pnp1261 (F2)
open Found.Pnp1279 (vw Cons CovW)
open Found.Pnp1282 (Up Inc)
open Found.Pnp1283 (valW)
open Found.Pnp1285 (Qc)

theorem frame_Y (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat)
    (hsz : mw + b <= sz) (hb : 1 <= sz) (c : Cfg) (k : Nat) (hok : ProgOK mw xw p k) (d : V2)
    (N M B : Nat) (Acc : V2 -> Bool)
    (H : Nat -> List (Prod Nat Nat)) (J : Nat -> Bool) (g : Nat -> V2)
    (hB : forall j, (prH sz k H j).length * M <= B)
    (h0 : H 0 = skT mw xw p b sz c k 0)
    (hcone : forall j, j < N + 1 -> forall l, Up (prH sz k H) J j l -> Inc l -> l.length <= M)
    (T : Nat -> Prop)
    (h0step : (forall w, (forall e, e ∈ w -> e.1 < 0) -> w.length <= B ->
        Cons d (prH sz k H) (F2 mw xw p b sz c k H) J g w -> CovW (prH sz k H) J w 0 ->
        Qc (F2 mw xw p b sz c k H) J g H Acc N 0
          (valW d (prH sz k H) (F2 mw xw p b sz c k H) J g w 0) (look (vw d J g w) (prH sz k H 0))) /\ T 0)
    (hsucc : forall j, j + 1 < N + 1 -> (forall u, u <= j + 1 -> H u = skT mw xw p b sz c k u) ->
      (forall u, u < j + 1 -> T u) -> (forall w, (forall e, e ∈ w -> e.1 < (j + 1)) -> w.length <= B ->
        Cons d (prH sz k H) (F2 mw xw p b sz c k H) J g w -> CovW (prH sz k H) J w (j + 1) ->
        Qc (F2 mw xw p b sz c k H) J g H Acc N (j + 1)
          (valW d (prH sz k H) (F2 mw xw p b sz c k H) J g w (j + 1)) (look (vw d J g w) (prH sz k H (j + 1)))) /\ T (j + 1)) :
    forall j, j < N + 1 -> (forall w, (forall e, e ∈ w -> e.1 < j) -> w.length <= B ->
        Cons d (prH sz k H) (F2 mw xw p b sz c k H) J g w -> CovW (prH sz k H) J w j ->
        Qc (F2 mw xw p b sz c k H) J g H Acc N j
          (valW d (prH sz k H) (F2 mw xw p b sz c k H) J g w j) (look (vw d J g w) (prH sz k H j))) /\ T j :=
  Found.Pnp1908.ind_frameTB mw xw p b sz hsz hb c k hok d N M B Acc H J g hB h0 hcone T
    (fun j => match j with
      | 0 => fun _ _ _ => h0step
      | j + 1 => fun hj hH hT => hsucc j hj hH hT)

theorem frame_sk (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat)
    (hsz : mw + b <= sz) (hb : 1 <= sz) (c : Cfg) (k : Nat) (hok : ProgOK mw xw p k) (d : V2)
    (N M B m : Nat) (Acc : V2 -> Bool) (hmN : m < N)
    (H : Nat -> List (Prod Nat Nat)) (J : Nat -> Bool) (g : Nat -> V2)
    (hB : forall j, (prH sz k H j).length * M <= B)
    (h0 : H 0 = skT mw xw p b sz c k 0)
    (hcone : forall j, j < N + 1 -> forall l, Up (prH sz k H) J j l -> Inc l -> l.length <= M)
    (T : Nat -> Prop)
    (h0step : (forall w, (forall e, e ∈ w -> e.1 < 0) -> w.length <= B ->
        Cons d (prH sz k H) (F2 mw xw p b sz c k H) J g w -> CovW (prH sz k H) J w 0 ->
        Qc (F2 mw xw p b sz c k H) J g H Acc N 0
          (valW d (prH sz k H) (F2 mw xw p b sz c k H) J g w 0) (look (vw d J g w) (prH sz k H 0))) /\ T 0)
    (hsucc : forall j, j + 1 < N + 1 -> (forall u, u <= j + 1 -> H u = skT mw xw p b sz c k u) ->
      (forall u, u < j + 1 -> T u) -> (forall w, (forall e, e ∈ w -> e.1 < (j + 1)) -> w.length <= B ->
        Cons d (prH sz k H) (F2 mw xw p b sz c k H) J g w -> CovW (prH sz k H) J w (j + 1) ->
        Qc (F2 mw xw p b sz c k H) J g H Acc N (j + 1)
          (valW d (prH sz k H) (F2 mw xw p b sz c k H) J g w (j + 1)) (look (vw d J g w) (prH sz k H (j + 1)))) /\ T (j + 1)) :
    forall u, u <= m + 1 -> H u = skT mw xw p b sz c k u :=
  Found.Pnp1908.sk_indB mw xw p b sz hsz hb c k hok d N M B m Acc hmN H J g hB h0
    (fun j hj => hcone j (Nat.lt_of_lt_of_le hj (Nat.succ_le_succ (Nat.le_of_lt hmN))))
    (fun j hj => (frame_Y mw xw p b sz hsz hb c k hok d N M B Acc H J g hB h0 hcone T h0step hsucc j
      (Nat.lt_of_lt_of_le hj (Nat.succ_le_succ (Nat.le_of_lt hmN)))).1)

end Found.Pnp1915

#print axioms Found.Pnp1915.frame_Y
#print axioms Found.Pnp1915.frame_sk
