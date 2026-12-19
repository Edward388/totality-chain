/-
  T330 piece 1920. found/Pnp1920 -- every goal cell of the certificate from the bounded frame (route
  (a)-2, PNP_MAP note 91 progress 590, completeness step H9d1e25-10p): cells_all (Pnp1789) gets the goal
  cells of the certificate (claimed predecessors prP K C, certificate set jOff J, the delayed program)
  through every consistent covering list from the checks of each later block through every list, with
  no table facts in its induction. cells_allY gets the same conclusion from the checks of each later
  block through node-bounded lists with true predecessors, given the true skeleton up to the block and a
  table fact T below it, and giving T at the block (the form chk_stepZ of Pnp1914 concludes): the
  bounded frame frame_Y (Pnp1915) over the true predecessors and jOff J, with node 0 from step0_dly and
  the later blocks lifted by lift_dlyB (Pnp1919); then chk_all (Pnp1916) for every list and chk_pr
  (Pnp1917) with prP_eq (Pnp1287) for the claimed predecessors. The cone bound moves between the two
  predecessor functions (up_pr).

  up_pr, cells_allY.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1789
import found.Pnp1915
import found.Pnp1916
import found.Pnp1917
import found.Pnp1919

namespace Found.Pnp1920

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp690 (look)
open Found.Pnp752 (V2)
open Found.Pnp741 (prH)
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

theorem up_pr (pr1 pr2 : Nat -> List Nat) (hP : forall u, pr1 u = pr2 u) (J : Nat -> Bool) (j : Nat) :
    forall (l : List Nat), Up pr2 J j l -> Up pr1 J j l
  | [], _ => Up.nil
  | x :: l, h => by
    cases h with
    | cons _ _ hl hx =>
      refine Up.cons x l (up_pr pr1 pr2 hP J j l hl) ?_
      cases hx with
      | inl e => exact Or.inl e
      | inr q =>
        obtain ⟨hJ, v, hv, hJv, hxv⟩ := q
        exact Or.inr ⟨hJ, v, hv, hJv, (hP v) ▸ hxv⟩

theorem cells_allY (mw : Nat) (xw : List (List Bool)) (P : List IIns) (hP : ClosedP P) (b sz K : Nat)
    (hsz : mw + (b + 1) <= sz) (hb : 1 <= sz) (hokP : ProgOK mw xw P K) (d : V2)
    (N M B : Nat) (hN : 1 <= N) (Acc : V2 -> Bool)
    (H : Nat -> List (Prod Nat Nat)) (J : Nat -> Bool) (hJ0 : J 0 = true)
    (C : Nat -> Nat -> Nat -> Prod Bool Nat)
    (xs : List (List Bool)) (kk W : Nat) (Ps : Nat -> List Bool) (ps : List Bool) (skT' : Nat -> List (Prod Nat Nat))
    (hall : forall j r e w', r < K -> e < 2 -> LCk (tp sz H r e (j + 1)) (j + 1) (C (j + 1) r e).1 (C (j + 1) r e).2 w')
    (hB : forall j, (prH sz K H j).length * M <= B)
    (h0 : H 0 = skT mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) K 0)
    (hcone : forall j, j < N + 1 -> forall l, Up (prP K C) (jOff J) j l -> Inc l -> l.length <= M)
    (hsk1 : H 1 = Found.Pnp740.skL (fun _ => (0, 0)) K)
    (hpc : Found.Pnp1354.allF (Found.Pnp1289.rdL xs kk (binV (Found.Pnp1294.rA ps [])) W []) = true)
    (hz : forall r, r < K -> Found.Pnp1354.allF (Found.Pnp1289.rdL xs kk (binV (Found.Pnp1294.rA (Ps r) [])) W []) = true)
    (T : Nat -> Prop) (hT0 : T 0)
    (CHY : forall m, m + 1 < N + 1 ->
      (forall u, u <= m + 1 -> H u = skT mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) K u) ->
      (forall u, u < m + 1 -> T u) -> (forall w : List (Prod Nat V2), (forall e, e ∈ w -> e.1 < (m + 1)) -> w.length <= B ->
        Cons d (prH sz K H) (F2 mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) K H) J (Found.Pnp1479.tv xs kk W K Ps (Found.Pnp1502.pcTab xs kk W ps) skT') w -> CovW (prH sz K H) J w (m + 1) ->
        Qc (F2 mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) K H) J (Found.Pnp1479.tv xs kk W K Ps (Found.Pnp1502.pcTab xs kk W ps) skT') H Acc N (m + 1)
          (valW d (prH sz K H) (F2 mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) K H) J (Found.Pnp1479.tv xs kk W K Ps (Found.Pnp1502.pcTab xs kk W ps) skT') w (m + 1)) (look (vw d J (Found.Pnp1479.tv xs kk W K Ps (Found.Pnp1502.pcTab xs kk W ps) skT') w) ((prH sz K H) (m + 1)))) /\ T (m + 1)) :
    forall j, j < N + 1 -> forall w : List (Prod Nat V2), w.length <= B ->
        Cons d (prP K C) (F2 mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) K H) (jOff J) (Found.Pnp1479.tv xs kk W K Ps (Found.Pnp1502.pcTab xs kk W ps) skT') w -> CovW (prP K C) (jOff J) w j ->
        Qc (F2 mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) K H) (jOff J) (Found.Pnp1479.tv xs kk W K Ps (Found.Pnp1502.pcTab xs kk W ps) skT') H Acc N j
          (valW d (prP K C) (F2 mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) K H) (jOff J) (Found.Pnp1479.tv xs kk W K Ps (Found.Pnp1502.pcTab xs kk W ps) skT') w j) (look (vw d (jOff J) (Found.Pnp1479.tv xs kk W K Ps (Found.Pnp1502.pcTab xs kk W ps) skT') w) ((prP K C) j)) := by
  have hPe : forall u, prP K C u = prH sz K H u := fun u => Found.Pnp1287.prP_eq sz K H C hall u
  have hPe' : forall u, prH sz K H u = prP K C u := fun u => (hPe u).symm
  have hconeH : forall j, j < N + 1 -> forall l, Up (prH sz K H) (jOff J) j l -> Inc l -> l.length <= M :=
    fun j hj l hu hi => hcone j hj l (up_pr (prP K C) (prH sz K H) hPe (jOff J) j l hu) hi
  have hok := Found.Pnp1774.ok_dly mw xw P K (b + 1) hokP
  have fr := Found.Pnp1915.frame_Y mw xw (dlyP P (b + 1)) (b + 1) sz hsz hb (Cfg.mk (P.length + 1) eR) K hok d
    N M B Acc H (jOff J) (Found.Pnp1479.tv xs kk W K Ps (Found.Pnp1502.pcTab xs kk W ps) skT') hB h0 hconeH T
    ⟨Found.Pnp1919.step0_dly mw xw P hP b sz K H hsk1 d J _ Acc N B hN, hT0⟩
    (fun m hm hsk hTb => ⟨Found.Pnp1919.lift_dlyB mw xw P hP b sz K hok H d (prH sz K H) rfl J hJ0 xs kk W Ps ps skT'
      hpc hz Acc N m B (CHY m hm hsk hTb).1, (CHY m hm hsk hTb).2⟩)
  have all := Found.Pnp1916.chk_all d (prH sz K H) (F2 mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) K H) (jOff J) (Found.Pnp1479.tv xs kk W K Ps (Found.Pnp1502.pcTab xs kk W ps) skT') (Found.Pnp741.prH_lt sz K H) N M B hB hconeH
    (Qc (F2 mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) K H) (jOff J) (Found.Pnp1479.tv xs kk W K Ps (Found.Pnp1502.pcTab xs kk W ps) skT') H Acc N) (fun j hj => (fr j hj).1)
  exact Found.Pnp1917.chk_pr d (prP K C) (prH sz K H) (F2 mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) K H) (jOff J) (Found.Pnp1479.tv xs kk W K Ps (Found.Pnp1502.pcTab xs kk W ps) skT') hPe B N (Qc (F2 mw xw (dlyP P (b + 1)) (b + 1) sz (Cfg.mk (P.length + 1) eR) K H) (jOff J) (Found.Pnp1479.tv xs kk W K Ps (Found.Pnp1502.pcTab xs kk W ps) skT') H Acc N) all

end Found.Pnp1920

#print axioms Found.Pnp1920.up_pr
#print axioms Found.Pnp1920.cells_allY
