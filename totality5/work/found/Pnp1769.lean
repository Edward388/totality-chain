/-
  T330 piece 1769. found/Pnp1769 -- the induction frame in the claimed-predecessor form (route (a)-2,
  PNP_MAP note 91 progress 418, completeness step H6z-17a): the certificate of ppst_acc (Pnp1553) states
  its checks over the claimed predecessor lists prP k C (Pnp1287), the soundness frame ind_frame
  (Pnp1768) over the true-skeleton lists prH sz k H. With the claims checked (LCk) the two lists agree
  at every block (prP_eq), and the goal check moves between the forms (qc_tr, through up_tr, cov_tr,
  cons_tr, valW_tr of Pnp1288). So the frame holds in the claimed form (ind_frameP).

  qc_tr, ind_frameP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1768
import found.Pnp1288

namespace Found.Pnp1769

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

theorem qc_tr (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (k : Nat) (d : V2)
    (N B : Nat) (Acc : V2 -> Bool) (H : Nat -> List (Prod Nat Nat)) (J : Nat -> Bool) (g : Nat -> V2)
    (pr pr' : Nat -> List Nat) (hP : forall j, pr j = pr' j) (j : Nat) :
    (fun j => forall w, w.length <= B ->
        Cons d pr (F2 mw xw p b sz c k H) J g w -> CovW pr J w j ->
        Qc (F2 mw xw p b sz c k H) J g H Acc N j
          (valW d pr (F2 mw xw p b sz c k H) J g w j) (look (vw d J g w) (pr j))) j -> (fun j => forall w, w.length <= B ->
        Cons d pr' (F2 mw xw p b sz c k H) J g w -> CovW pr' J w j ->
        Qc (F2 mw xw p b sz c k H) J g H Acc N j
          (valW d pr' (F2 mw xw p b sz c k H) J g w j) (look (vw d J g w) (pr' j))) j := by
  intro h w hw hc hv
  have q := h w hw (Found.Pnp1288.cons_tr d pr' pr (fun j => (hP j).symm) _ J g w hc)
    (Found.Pnp1288.cov_tr pr' pr (fun j => (hP j).symm) J w j hv)
  rw [Found.Pnp1288.valW_tr d pr pr' hP _ J g w j, hP j] at q
  exact q

theorem ind_frameP (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat)
    (hsz : mw + b <= sz) (hb : 1 <= sz) (c : Cfg) (k : Nat) (hok : ProgOK mw xw p k) (d : V2)
    (N M B : Nat) (Acc : V2 -> Bool)
    (H : Nat -> List (Prod Nat Nat)) (J : Nat -> Bool) (g : Nat -> V2) (C : Nat -> Nat -> Nat -> Prod Bool Nat)
    (hall : forall j r e w', r < k -> e < 2 -> LCk (tp sz H r e (j + 1)) (j + 1) (C (j + 1) r e).1 (C (j + 1) r e).2 w')
    (hB : forall j, (prH sz k H j).length * M <= B)
    (h0 : H 0 = skT mw xw p b sz c k 0)
    (hcone : forall j, j < N + 1 -> forall l, Up (prP k C) J j l -> Inc l -> l.length <= M)
    (hstep : forall j, j < N + 1 -> (forall u, u <= j -> H u = skT mw xw p b sz c k u) -> (fun j => forall w, w.length <= B ->
        Cons d (prP k C) (F2 mw xw p b sz c k H) J g w -> CovW (prP k C) J w j ->
        Qc (F2 mw xw p b sz c k H) J g H Acc N j
          (valW d (prP k C) (F2 mw xw p b sz c k H) J g w j) (look (vw d J g w) ((prP k C) j))) j) :
    forall j, j < N + 1 -> (fun j => forall w, w.length <= B ->
        Cons d (prP k C) (F2 mw xw p b sz c k H) J g w -> CovW (prP k C) J w j ->
        Qc (F2 mw xw p b sz c k H) J g H Acc N j
          (valW d (prP k C) (F2 mw xw p b sz c k H) J g w j) (look (vw d J g w) ((prP k C) j))) j := by
  have hP : forall j, prP k C j = prH sz k H j := Found.Pnp1287.prP_eq sz k H C hall
  intro j hj
  apply qc_tr mw xw p b sz c k d N B Acc H J g (prH sz k H) (prP k C) (fun j => (hP j).symm) j
  exact Found.Pnp1768.ind_frame mw xw p b sz hsz hb c k hok d N M B Acc H J g hB h0
    (fun j hj l hu hi => hcone j hj l (Found.Pnp1288.up_tr _ _ (fun j => (hP j).symm) J j l hu) hi)
    (fun j hj hs => qc_tr mw xw p b sz c k d N B Acc H J g (prP k C) (prH sz k H) hP j (hstep j hj hs)) j hj

end Found.Pnp1769

#print axioms Found.Pnp1769.qc_tr
#print axioms Found.Pnp1769.ind_frameP
