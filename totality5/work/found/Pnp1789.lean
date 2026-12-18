/-
  T330 piece 1789. found/Pnp1789 -- every goal cell of the certificate from the later checks
  (route (a)-2, PNP_MAP note 91 progress 440, completeness step H9c3): for the delayed program
  P' = dlyP P (b + 1) started at pc |P| + 1 with empty registers, the certificate set jOff J (node 0
  outside J, Pnp1777), the table values tv and the claim count equal to the register count K, the
  goal cells of all blocks j < N + 1 through every consistent covering list (the fourth part of
  ppst_acc, Pnp1553) follow from: the claim checks (LCk), the cone bound, the first skeleton, the
  (0, 0) skeleton at node 1, node 0 in the checker set J, the zero node facts of node 0, and for each
  later block m + 1, with the skeleton true up to m + 1, the goal cell of m + 1 in the checker set
  through every consistent covering list (CH m), the form chk_honC (Pnp1763) gives (cells_all: qc_all
  of Pnp1770 with block0_cell of Pnp1787 and lift_dly of Pnp1788).

  cells_all.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1788
import found.Pnp1770
import found.Pnp1774

namespace Found.Pnp1789

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp690 (look)
open Found.Pnp740 (skL)
open Found.Pnp741 (prH)
open Found.Pnp752 (V2)
open Found.Pnp1254 (skT)
open Found.Pnp1256 (ProgOK)
open Found.Pnp1516 (ClosedP)
open Found.Pnp1261 (F2)
open Found.Pnp1279 (vw Cons CovW)
open Found.Pnp1282 (Up Inc)
open Found.Pnp1283 (valW)
open Found.Pnp1285 (Qc)
open Found.Pnp1286 (LCk)
open Found.Pnp1287 (prP tp)
open Found.Pnp1772 (dlyP)
open Found.Pnp1775 (eR)
open Found.Pnp1777 (jOff)

theorem cells_all (mw : Nat) (xw : List (List Bool)) (P : List IIns) (hP : ClosedP P) (b sz K : Nat)
    (hsz : mw + (b + 1) <= sz) (hb : 1 <= sz) (hokP : ProgOK mw xw P K) (d : V2)
    (N M B : Nat) (hN : 1 <= N) (Acc : V2 -> Bool)
    (H : Nat -> List (Prod Nat Nat)) (J : Nat -> Bool) (hJ0 : J 0 = true)
    (C : Nat -> Nat -> Nat -> Prod Bool Nat)
    (xs : List (List Bool)) (kk W : Nat) (Ps : Nat -> List Bool) (ps : List Bool) (skT' : Nat -> List (Prod Nat Nat))
    (hall : forall j r e w', r < K -> e < 2 -> LCk (tp sz H r e (j + 1)) (j + 1) (C (j + 1) r e).1 (C (j + 1) r e).2 w')
    (hB : forall j, (prH sz K H j).length * M <= B)
    (h0 : H 0 = skT mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) K 0)
    (hcone : forall j, j < N + 1 -> forall l, Up (prP K C) (jOff J) j l -> Inc l -> l.length <= M)
    (hsk1 : H 1 = skL (fun _ => (0, 0)) K)
    (hpc : Found.Pnp1354.allF (Found.Pnp1289.rdL xs kk (binV (Found.Pnp1294.rA ps [])) W []) = true)
    (hz : forall r, r < K -> Found.Pnp1354.allF (Found.Pnp1289.rdL xs kk (binV (Found.Pnp1294.rA (Ps r) [])) W []) = true)
    (CH : forall m, m + 1 < N + 1 ->
      (forall u, u <= m + 1 -> H u = skT mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) K u) ->
      forall w0 : List (Prod Nat V2), Cons d (prP K C) (F2 mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) K H) J (Found.Pnp1479.tv xs kk W K Ps (Found.Pnp1502.pcTab xs kk W ps) skT') w0 ->
        CovW (prP K C) J w0 (m + 1) -> Qc (F2 mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) K H) J (Found.Pnp1479.tv xs kk W K Ps (Found.Pnp1502.pcTab xs kk W ps) skT') H Acc N (m + 1) (valW d (prP K C) (F2 mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) K H) J (Found.Pnp1479.tv xs kk W K Ps (Found.Pnp1502.pcTab xs kk W ps) skT') w0 (m + 1)) (look (vw d J (Found.Pnp1479.tv xs kk W K Ps (Found.Pnp1502.pcTab xs kk W ps) skT') w0) (prP K C (m + 1)))) :
    forall j, j < N + 1 -> forall w : List (Prod Nat V2), w.length <= B ->
      Cons d (prP K C) (F2 mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) K H) (jOff J) (Found.Pnp1479.tv xs kk W K Ps (Found.Pnp1502.pcTab xs kk W ps) skT') w -> CovW (prP K C) (jOff J) w j ->
      Qc (F2 mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) K H) (jOff J) (Found.Pnp1479.tv xs kk W K Ps (Found.Pnp1502.pcTab xs kk W ps) skT') H Acc N j (valW d (prP K C) (F2 mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) K H) (jOff J) (Found.Pnp1479.tv xs kk W K Ps (Found.Pnp1502.pcTab xs kk W ps) skT') w j) (look (vw d (jOff J) (Found.Pnp1479.tv xs kk W K Ps (Found.Pnp1502.pcTab xs kk W ps) skT') w) (prP K C j)) :=
  Found.Pnp1770.qc_all mw xw (dlyP P (b + 1)) (b + 1) sz hsz hb (Cfg.mk (P.length + 1) eR) K
    (Found.Pnp1774.ok_dly mw xw P K (b + 1) hokP) d N M B Acc H (jOff J) _ C hall hB h0 hcone
    (Found.Pnp1787.block0_cell mw xw P hP b sz K H hsk1 d K C J _ Acc N B hN)
    (fun m hm hsk w _ hc hv => Found.Pnp1788.lift_dly mw xw P hP b sz K
      (Found.Pnp1774.ok_dly mw xw P K (b + 1) hokP) H d K C J hJ0 xs kk W Ps ps skT' hpc hz Acc N m
      (CH m hm hsk) w hc hv)

end Found.Pnp1789

#print axioms Found.Pnp1789.cells_all
