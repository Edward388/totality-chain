/-
  T330 piece 1908. found/Pnp1908 -- the induction frame with node-bounded witness lists (route (a)-2,
  PNP_MAP note 91 progress 577, completeness step H9d1e25-10d): sk_ind (Pnp1767), sk_step and ind_frame
  (Pnp1768) and ind_frameT (Pnp1790) with the step asked only through consistent lists whose nodes are
  below the block (sk_indB, sk_stepB, ind_frameB, ind_frameTB): the frame feeds its step only the
  covering lists of chk_iffB (Pnp1907), whose nodes are below the block. With this frame the checker's
  step needs the table skeleton of the block string to agree with the fixed one only up to the block.

  sk_indB, sk_stepB, ind_frameB, ind_frameTB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1907
import found.Pnp1790

namespace Found.Pnp1908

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
open Found.Pnp1283 (valW)
open Found.Pnp1285 (Qc)

theorem sk_indB (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat)
    (hsz : mw + b <= sz) (hb : 1 <= sz) (c : Cfg) (k : Nat) (hok : ProgOK mw xw p k) (d : V2)
    (N M B m : Nat) (Acc : V2 -> Bool) (hmN : m < N)
    (H : Nat -> List (Prod Nat Nat)) (J : Nat -> Bool) (g : Nat -> V2)
    (hB : forall j, (prH sz k H j).length * M <= B)
    (h0 : H 0 = skT mw xw p b sz c k 0)
    (hcone : forall j, j < m + 1 -> forall l, Up (prH sz k H) J j l -> Inc l -> l.length <= M)
    (hchk : forall j, j < m + 1 -> forall w, (forall e, e ∈ w -> e.1 < j) -> w.length <= B ->
      Cons d (prH sz k H) (F2 mw xw p b sz c k H) J g w -> CovW (prH sz k H) J w j ->
      Qc (F2 mw xw p b sz c k H) J g H Acc N j
        (valW d (prH sz k H) (F2 mw xw p b sz c k H) J g w j) (look (vw d J g w) (prH sz k H j))) :
    forall u, u <= m + 1 -> H u = skT mw xw p b sz c k u := by
  have q := Found.Pnp1907.chk_iffB d (prH sz k H) (F2 mw xw p b sz c k H) J g (prH_lt sz k H) m M B hB hcone
    (Qc (F2 mw xw p b sz c k H) J g H Acc N) hchk
  apply Found.Pnp1766.sk_below mw xw p b sz c k H (m + 1) h0
  intro j' hj'
  have hle : j' <= m := Nat.le_of_lt_succ hj'
  have hjN : j' < N := Nat.lt_of_le_of_lt hle hmN
  have fs := Found.Pnp1266.full_sound_b mw xw p b sz hsz hb c k hok d j' H J g
    (fun j hj hJ => (q j (Nat.lt_of_lt_of_le hj (Nat.succ_le_succ hle))).1 hJ)
    (fun j hj => (q j (Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hj hle))).2.1 (Nat.lt_trans hj hjN))
    h0
  rw [(q j' hj').2.1 hjN, fs]

theorem sk_stepB (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat)
    (hsz : mw + b <= sz) (hb : 1 <= sz) (c : Cfg) (k : Nat) (hok : ProgOK mw xw p k) (d : V2)
    (N M B : Nat) (Acc : V2 -> Bool)
    (H : Nat -> List (Prod Nat Nat)) (J : Nat -> Bool) (g : Nat -> V2)
    (hB : forall j, (prH sz k H j).length * M <= B)
    (h0 : H 0 = skT mw xw p b sz c k 0)
    (hcone : forall j, j < N + 1 -> forall l, Up (prH sz k H) J j l -> Inc l -> l.length <= M) :
    forall j, j < N + 1 -> (forall j', j' < j -> (fun j => forall w, (forall e, e ∈ w -> e.1 < j) -> w.length <= B ->
        Cons d (prH sz k H) (F2 mw xw p b sz c k H) J g w -> CovW (prH sz k H) J w j ->
        Qc (F2 mw xw p b sz c k H) J g H Acc N j
          (valW d (prH sz k H) (F2 mw xw p b sz c k H) J g w j) (look (vw d J g w) (prH sz k H j))) j') ->
      forall u, u <= j -> H u = skT mw xw p b sz c k u
  | 0, _, _ => fun u hu => by
      cases u with
      | zero => exact h0
      | succ u => exact absurd hu (Nat.not_succ_le_zero u)
  | m + 1, hj, ih => sk_indB mw xw p b sz hsz hb c k hok d N M B m Acc (Nat.lt_of_succ_lt_succ hj) H J g hB h0
      (fun j hj' => hcone j (Nat.lt_trans hj' hj)) ih


theorem ind_frameB (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat)
    (hsz : mw + b <= sz) (hb : 1 <= sz) (c : Cfg) (k : Nat) (hok : ProgOK mw xw p k) (d : V2)
    (N M B : Nat) (Acc : V2 -> Bool)
    (H : Nat -> List (Prod Nat Nat)) (J : Nat -> Bool) (g : Nat -> V2)
    (hB : forall j, (prH sz k H j).length * M <= B)
    (h0 : H 0 = skT mw xw p b sz c k 0)
    (hcone : forall j, j < N + 1 -> forall l, Up (prH sz k H) J j l -> Inc l -> l.length <= M)
    (hstep : forall j, j < N + 1 -> (forall u, u <= j -> H u = skT mw xw p b sz c k u) -> (fun j => forall w, (forall e, e ∈ w -> e.1 < j) -> w.length <= B ->
        Cons d (prH sz k H) (F2 mw xw p b sz c k H) J g w -> CovW (prH sz k H) J w j ->
        Qc (F2 mw xw p b sz c k H) J g H Acc N j
          (valW d (prH sz k H) (F2 mw xw p b sz c k H) J g w j) (look (vw d J g w) (prH sz k H j))) j) :
    forall j, j < N + 1 -> (fun j => forall w, (forall e, e ∈ w -> e.1 < j) -> w.length <= B ->
        Cons d (prH sz k H) (F2 mw xw p b sz c k H) J g w -> CovW (prH sz k H) J w j ->
        Qc (F2 mw xw p b sz c k H) J g H Acc N j
          (valW d (prH sz k H) (F2 mw xw p b sz c k H) J g w j) (look (vw d J g w) (prH sz k H j))) j :=
  Found.Pnp1765.bnd_ind (N + 1) _ (fun j hj ih =>
    hstep j hj (sk_stepB mw xw p b sz hsz hb c k hok d N M B Acc H J g hB h0 hcone j hj ih))

theorem ind_frameTB (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat)
    (hsz : mw + b <= sz) (hb : 1 <= sz) (c : Cfg) (k : Nat) (hok : ProgOK mw xw p k) (d : V2)
    (N M B : Nat) (Acc : V2 -> Bool)
    (H : Nat -> List (Prod Nat Nat)) (J : Nat -> Bool) (g : Nat -> V2)
    (hB : forall j, (prH sz k H j).length * M <= B)
    (h0 : H 0 = skT mw xw p b sz c k 0)
    (hcone : forall j, j < N + 1 -> forall l, Up (prH sz k H) J j l -> Inc l -> l.length <= M)
    (T : Nat -> Prop)
    (hstep : forall j, j < N + 1 -> (forall u, u <= j -> H u = skT mw xw p b sz c k u) ->
      (forall u, u < j -> T u) -> (fun j => forall w, (forall e, e ∈ w -> e.1 < j) -> w.length <= B ->
        Cons d (prH sz k H) (F2 mw xw p b sz c k H) J g w -> CovW (prH sz k H) J w j ->
        Qc (F2 mw xw p b sz c k H) J g H Acc N j
          (valW d (prH sz k H) (F2 mw xw p b sz c k H) J g w j) (look (vw d J g w) (prH sz k H j))) j /\ T j) :
    forall j, j < N + 1 -> (fun j => forall w, (forall e, e ∈ w -> e.1 < j) -> w.length <= B ->
        Cons d (prH sz k H) (F2 mw xw p b sz c k H) J g w -> CovW (prH sz k H) J w j ->
        Qc (F2 mw xw p b sz c k H) J g H Acc N j
          (valW d (prH sz k H) (F2 mw xw p b sz c k H) J g w j) (look (vw d J g w) (prH sz k H j))) j /\ T j :=
  Found.Pnp1765.bnd_ind (N + 1) _ (fun j hj ih =>
    hstep j hj (sk_stepB mw xw p b sz hsz hb c k hok d N M B Acc H J g hB h0 hcone j hj
      (fun j' hj' => (ih j' hj').1)) (fun u hu => (ih u hu).2))

end Found.Pnp1908

#print axioms Found.Pnp1908.sk_indB
#print axioms Found.Pnp1908.sk_stepB
#print axioms Found.Pnp1908.ind_frameB
#print axioms Found.Pnp1908.ind_frameTB
