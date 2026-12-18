/-
  T330 piece 1788. found/Pnp1788 -- the later goal cells in the certificate form (route (a)-2,
  PNP_MAP note 91 progress 439, completeness step H9c2): the accepted honest cone check gives the goal
  cell of a block j + 1 through every consistent covering list of the checker set J (chk_honC,
  Pnp1763), which has node 0 in it (jany0, Pnp1783). Removing the node-0 entries (rm0) turns a
  consistent covering list of the certificate set jOff J into one of J, so the goal cell moves to the
  certificate set (lift_cell, through cons_rm0, covw_rm0, qc_move of Pnp1785). For the delayed
  program the read relation is RdV of Pnp1786: F2 is invariant under it (f2_rdv) and the table value
  of node 0 is related to the block-0 value (rdv0 with v2_dly0, Pnp1775), so the lift holds with only
  the zero node facts of node 0 as hypotheses (lift_dly).

  lift_cell, lift_dly.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1786
import found.Pnp1787

namespace Found.Pnp1788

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
open Found.Pnp1287 (prP)
open Found.Pnp1772 (dlyP)
open Found.Pnp1775 (eR)
open Found.Pnp1777 (jOff)
open Found.Pnp1786 (RdV)

theorem lift_cell (d : V2) (pr : Nat -> List Nat) (hp0 : pr 0 = []) (F : Nat -> List V2 -> V2)
    (J : Nat -> Bool) (hJ0 : J 0 = true) (g : Nat -> V2) (Rv : V2 -> V2 -> Prop) (hR : forall a, Rv a a)
    (hR0 : Rv (g 0) (F 0 []))
    (hF : forall j (f f' : Nat -> V2) (is : List Nat), (forall i, i ∈ is -> Rv (f i) (f' i)) ->
      F (j + 1) (look f is) = F (j + 1) (look f' is))
    (H : Nat -> List (Prod Nat Nat)) (Acc : V2 -> Bool) (N j : Nat)
    (CH : forall w0 : List (Prod Nat V2), Cons d pr F J g w0 -> CovW pr J w0 (j + 1) ->
      Qc F J g H Acc N (j + 1) (valW d pr F J g w0 (j + 1)) (look (vw d J g w0) (pr (j + 1)))) :
    forall w : List (Prod Nat V2), Cons d pr F (jOff J) g w -> CovW pr (jOff J) w (j + 1) ->
      Qc F (jOff J) g H Acc N (j + 1) (valW d pr F (jOff J) g w (j + 1)) (look (vw d (jOff J) g w) (pr (j + 1))) :=
  fun w hc hv => Found.Pnp1785.qc_move d pr hp0 F J hJ0 g Rv hR hR0 hF H Acc N j w hc hv
    (CH (Found.Pnp1785.rm0 w) (Found.Pnp1785.cons_rm0 d pr hp0 F J hJ0 g Rv hR hR0 hF w hc)
      (Found.Pnp1785.covw_rm0 pr J hJ0 w (j + 1) hv))

theorem lift_dly (mw : Nat) (xw : List (List Bool)) (P : List IIns) (hP : ClosedP P) (b sz K : Nat)
    (hok : ProgOK mw xw (dlyP P (b + 1)) K) (H : Nat -> List (Prod Nat Nat))
    (d : V2) (kc : Nat) (C : Nat -> Nat -> Nat -> Prod Bool Nat) (J : Nat -> Bool) (hJ0 : J 0 = true)
    (xs : List (List Bool)) (kk W : Nat) (Ps : Nat -> List Bool) (ps : List Bool) (skT : Nat -> List (Prod Nat Nat))
    (hpc : Found.Pnp1354.allF (Found.Pnp1289.rdL xs kk (binV (Found.Pnp1294.rA ps [])) W []) = true)
    (hz : forall r, r < K -> Found.Pnp1354.allF (Found.Pnp1289.rdL xs kk (binV (Found.Pnp1294.rA (Ps r) [])) W []) = true)
    (Acc : V2 -> Bool) (N j : Nat)
    (CH : forall w0 : List (Prod Nat V2),
      Cons d (prP kc C) (F2 mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) K H) J
        (Found.Pnp1479.tv xs kk W K Ps (Found.Pnp1502.pcTab xs kk W ps) skT) w0 ->
      CovW (prP kc C) J w0 (j + 1) ->
      Qc (F2 mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) K H) J
        (Found.Pnp1479.tv xs kk W K Ps (Found.Pnp1502.pcTab xs kk W ps) skT) H Acc N (j + 1)
        (valW d (prP kc C) (F2 mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) K H) J
          (Found.Pnp1479.tv xs kk W K Ps (Found.Pnp1502.pcTab xs kk W ps) skT) w0 (j + 1))
        (look (vw d J (Found.Pnp1479.tv xs kk W K Ps (Found.Pnp1502.pcTab xs kk W ps) skT) w0) (prP kc C (j + 1)))) :
    forall w : List (Prod Nat V2),
      Cons d (prP kc C) (F2 mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) K H) (jOff J)
        (Found.Pnp1479.tv xs kk W K Ps (Found.Pnp1502.pcTab xs kk W ps) skT) w ->
      CovW (prP kc C) (jOff J) w (j + 1) ->
      Qc (F2 mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) K H) (jOff J)
        (Found.Pnp1479.tv xs kk W K Ps (Found.Pnp1502.pcTab xs kk W ps) skT) H Acc N (j + 1)
        (valW d (prP kc C) (F2 mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) K H) (jOff J)
          (Found.Pnp1479.tv xs kk W K Ps (Found.Pnp1502.pcTab xs kk W ps) skT) w (j + 1))
        (look (vw d (jOff J) (Found.Pnp1479.tv xs kk W K Ps (Found.Pnp1502.pcTab xs kk W ps) skT) w) (prP kc C (j + 1))) := by
  have e0 : F2 mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) K H 0 [] =
      Found.Pnp1261.v2 mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) K 0 := rfl
  have hR0 : RdV K (Found.Pnp1479.tv xs kk W K Ps (Found.Pnp1502.pcTab xs kk W ps) skT 0)
      (F2 mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) K H 0 []) := by
    rw [e0, Found.Pnp1775.v2_dly0 mw xw P hP b sz K]
    exact Found.Pnp1786.rdv0 xs kk W K Ps ps skT _ rfl
      (fun r i hr => by
        show nthC (nthLL (gLL (fun _ => []) K) r) i = none
        rw [Found.Pnp743.nthLL_gLL _ K r hr]
        rfl) hpc hz
  exact lift_cell d (prP kc C) rfl _ J hJ0 _ (RdV K) (Found.Pnp1786.rdv_refl K) hR0
    (fun j f f' is h => Found.Pnp1786.f2_rdv mw xw (dlyP P (b + 1)) (b + 1) sz _ K hok H j f f' is h)
    H Acc N j CH

end Found.Pnp1788

#print axioms Found.Pnp1788.lift_cell
#print axioms Found.Pnp1788.lift_dly
