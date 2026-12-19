/-
  T330 piece 1919. found/Pnp1919 -- the node-0 step and the later-block lift of the bounded frame for
  the delayed program (route (a)-2, PNP_MAP note 91 progress 589, completeness step H9d1e25-10o): for
  the delayed program dlyP P (b + 1) started at pc |P| + 1 with empty registers (Pnp1772-Pnp1775) and
  the certificate set jOff J, (1) a goal cell of block j + 1 in the checker set J through node-bounded
  lists moves to jOff J for any predecessor function with no predecessors at node 0 (lift_dlyB: the
  table value of node 0 reads as the true value of the delayed program at node 0, rdv0 and v2_dly0, and
  lift_cellB of Pnp1918); (2) the step form at node 0 holds, since a list with nodes below 0 is empty
  and block0_cell (Pnp1787) gives the goal cell through the empty list (step0_dly); (3) the honest-table
  fact at node 0 holds (tfh0_dly: its first part by rdv0, the rest needs 1 <= 0).

  lift_dlyB, nil_of_lt0, step0_dly, tfh0_dly.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1918
import found.Pnp1877

namespace Found.Pnp1919

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp690 (look)
open Found.Pnp731 (nthC)
open Found.Pnp743 (nthLL gLL)
open Found.Pnp752 (V2)
open Found.Pnp1256 (ProgOK)
open Found.Pnp1516 (ClosedP)
open Found.Pnp1261 (F2)
open Found.Pnp1279 (vw Cons CovW)
open Found.Pnp1283 (valW)
open Found.Pnp1285 (Qc)
open Found.Pnp741 (prH)
open Found.Pnp1772 (dlyP)
open Found.Pnp1775 (eR)
open Found.Pnp1777 (jOff)
open Found.Pnp1786 (RdV)

theorem hr0_dly (mw : Nat) (xw : List (List Bool)) (P : List IIns) (hP : ClosedP P) (b sz K : Nat)
    (xs : List (List Bool)) (kk W : Nat) (Ps : Nat -> List Bool) (ps : List Bool) (skT : Nat -> List (Prod Nat Nat))
    (hpc : Found.Pnp1354.allF (Found.Pnp1289.rdL xs kk (binV (Found.Pnp1294.rA ps [])) W []) = true)
    (hz : forall r, r < K -> Found.Pnp1354.allF (Found.Pnp1289.rdL xs kk (binV (Found.Pnp1294.rA (Ps r) [])) W []) = true) :
    RdV K (Found.Pnp1479.tv xs kk W K Ps (Found.Pnp1502.pcTab xs kk W ps) skT 0)
      (Found.Pnp1261.v2 mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) K 0) := by
  rw [Found.Pnp1775.v2_dly0 mw xw P hP b sz K]
  exact Found.Pnp1786.rdv0 xs kk W K Ps ps skT _ rfl
    (fun r i hr => by
      show nthC (nthLL (gLL (fun _ => []) K) r) i = none
      rw [Found.Pnp743.nthLL_gLL _ K r hr]
      rfl) hpc hz

theorem lift_dlyB (mw : Nat) (xw : List (List Bool)) (P : List IIns) (hP : ClosedP P) (b sz K : Nat)
    (hok : ProgOK mw xw (dlyP P (b + 1)) K) (H : Nat -> List (Prod Nat Nat))
    (d : V2) (pr : Nat -> List Nat) (hp0 : pr 0 = []) (J : Nat -> Bool) (hJ0 : J 0 = true)
    (xs : List (List Bool)) (kk W : Nat) (Ps : Nat -> List Bool) (ps : List Bool) (skT : Nat -> List (Prod Nat Nat))
    (hpc : Found.Pnp1354.allF (Found.Pnp1289.rdL xs kk (binV (Found.Pnp1294.rA ps [])) W []) = true)
    (hz : forall r, r < K -> Found.Pnp1354.allF (Found.Pnp1289.rdL xs kk (binV (Found.Pnp1294.rA (Ps r) [])) W []) = true)
    (Acc : V2 -> Bool) (N j B : Nat)
    (CH : forall w0 : List (Prod Nat V2), (forall e, e ∈ w0 -> e.1 < j + 1) -> w0.length <= B ->
      Cons d pr (F2 mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) K H) J
        (Found.Pnp1479.tv xs kk W K Ps (Found.Pnp1502.pcTab xs kk W ps) skT) w0 ->
      CovW pr J w0 (j + 1) ->
      Qc (F2 mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) K H) J
        (Found.Pnp1479.tv xs kk W K Ps (Found.Pnp1502.pcTab xs kk W ps) skT) H Acc N (j + 1)
        (valW d pr (F2 mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) K H) J
          (Found.Pnp1479.tv xs kk W K Ps (Found.Pnp1502.pcTab xs kk W ps) skT) w0 (j + 1))
        (look (vw d J (Found.Pnp1479.tv xs kk W K Ps (Found.Pnp1502.pcTab xs kk W ps) skT) w0) (pr (j + 1)))) :
    forall w : List (Prod Nat V2), (forall e, e ∈ w -> e.1 < j + 1) -> w.length <= B ->
      Cons d pr (F2 mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) K H) (jOff J)
        (Found.Pnp1479.tv xs kk W K Ps (Found.Pnp1502.pcTab xs kk W ps) skT) w ->
      CovW pr (jOff J) w (j + 1) ->
      Qc (F2 mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) K H) (jOff J)
        (Found.Pnp1479.tv xs kk W K Ps (Found.Pnp1502.pcTab xs kk W ps) skT) H Acc N (j + 1)
        (valW d pr (F2 mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) K H) (jOff J)
          (Found.Pnp1479.tv xs kk W K Ps (Found.Pnp1502.pcTab xs kk W ps) skT) w (j + 1))
        (look (vw d (jOff J) (Found.Pnp1479.tv xs kk W K Ps (Found.Pnp1502.pcTab xs kk W ps) skT) w) (pr (j + 1))) :=
  Found.Pnp1918.lift_cellB d pr hp0 _ J hJ0 _ (RdV K) (Found.Pnp1786.rdv_refl K)
    (hr0_dly mw xw P hP b sz K xs kk W Ps ps skT hpc hz)
    (fun j f f' is h => Found.Pnp1786.f2_rdv mw xw (dlyP P (b + 1)) (b + 1) sz _ K hok H j f f' is h)
    H Acc N j B CH

theorem nil_of_lt0 {α : Type} : forall (w : List (Prod Nat α)), (forall e, e ∈ w -> e.1 < 0) -> w = []
  | [], _ => rfl
  | e :: _, h => absurd (h e (List.Mem.head _)) (Nat.not_lt_zero _)

theorem step0_dly (mw : Nat) (xw : List (List Bool)) (P : List IIns) (hP : ClosedP P) (b sz K : Nat)
    (H : Nat -> List (Prod Nat Nat)) (hsk : H 1 = Found.Pnp740.skL (fun _ => (0, 0)) K)
    (d : V2) (J : Nat -> Bool) (g : Nat -> V2) (Acc : V2 -> Bool) (N B : Nat) (hN : 1 <= N) :
    forall w : List (Prod Nat V2), (forall e, e ∈ w -> e.1 < 0) -> w.length <= B ->
      Cons d (prH sz K H) (F2 mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) K H) (jOff J) g w ->
      CovW (prH sz K H) (jOff J) w 0 ->
      Qc (F2 mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) K H) (jOff J) g H Acc N 0
        (valW d (prH sz K H) (F2 mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) K H) (jOff J) g w 0)
        (look (vw d (jOff J) g w) (prH sz K H 0)) := by
  intro w hb _ _ _
  rw [nil_of_lt0 w hb]
  exact Found.Pnp1787.block0_cell mw xw P hP b sz K H hsk d K (fun _ _ _ => (false, 0)) J g Acc N B hN []
    (Nat.zero_le _) (fun e he => nomatch he) (fun v hv => nomatch hv)

theorem tfh0_dly (xs xs0 : List (List Bool)) (h k s T K : Nat) (C0 C1 Ps psC : Nat -> List Bool)
    (m b : Nat) (ps psPd : List Bool) (P : List IIns) (hP : ClosedP P) (sk : Nat -> List (Prod Nat Nat))
    (hpc : Found.Pnp1354.allF (Found.Pnp1289.rdL xs k (binV (Found.Pnp1294.rA ps [])) (2 * (h + 1)) []) = true)
    (hz : forall r, r < K -> Found.Pnp1354.allF (Found.Pnp1289.rdL xs k (binV (Found.Pnp1294.rA (Ps r) [])) (2 * (h + 1)) []) = true) :
    Found.Pnp1877.TFH xs xs0 h k s T K C0 C1 Ps psC (Cfg.mk (P.length + 1) eR) m (b + 1) ps psPd (dlyP P (b + 1)) sk 0 :=
  ⟨hr0_dly m xs0 P hP b (Found.Pnp1179.pw 2 s) K xs k (2 * (h + 1)) Ps ps sk hpc hz,
    fun h1 => absurd h1 (Nat.not_succ_le_zero 0)⟩

end Found.Pnp1919

#print axioms Found.Pnp1919.hr0_dly
#print axioms Found.Pnp1919.lift_dlyB
#print axioms Found.Pnp1919.nil_of_lt0
#print axioms Found.Pnp1919.step0_dly
#print axioms Found.Pnp1919.tfh0_dly
