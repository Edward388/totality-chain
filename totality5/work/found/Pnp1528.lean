/-
  T330 piece 1528. found/Pnp1528 -- one listed item gives the end pc hypothesis from the checks
  (route (a)-2, PNP_MAP note 91 progress 160): for the item at node j + 1 take the configuration cI
  whose pc is the value of the item's pc field and whose registers are those of the decoded
  configuration cfgD of the window configuration wc (cI is a good item configuration whatever wc is,
  so the loop applies to it). With the accepted records, the cover condition of block j + 1 and the
  universal claim check (as in Pnp1490.item_soundC), the registers of cI are those of wc (blk_sound,
  eqv_D of Pnp1433). The first predecessor j of j + 1 is covered (cov_first). item_hpcC: if cI passed
  the pc checks of c1_runP3 (Pnp1526) and the program is closed, the run of wc ends at pcTab (j + 1)
  and wc starts at the value of the item's pc field (so cfgD wc is a good item configuration too).

  cI, cov_first, item_hpcC.
    * cI, cov_first, item_hpcC.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1527
import found.Pnp1490

namespace Found.Pnp1528

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp752 (V2)
open Found.Pnp1179 (pw)
open Found.Pnp1237 (irunW)
open Found.Pnp1279 (lk CovW)
open Found.Pnp1286 (LCk)
open Found.Pnp1287 (prP prC tp)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1304 (mnL)
open Found.Pnp1354 (allF)
open Found.Pnp1357 (fixC)
open Found.Pnp1387 (skH)
open Found.Pnp1415 (tbT)
open Found.Pnp1430 (fN)
open Found.Pnp1431 (allA)
open Found.Pnp1433 (cfgD eqv_D blk_sound)
open Found.Pnp1437 (itemP)
open Found.Pnp1471 (Cof)
open Found.Pnp1479 (tv)
open Found.Pnp1502 (pcTab)
open Found.Pnp1516 (ClosedP)

/-- The item configuration: the pc field value and the decoded registers over wc. -/
def cI (wc : Cfg) (xs : List (List Bool)) (k Q W T : Nat) (C0 C1 Ps : Nat -> List Bool) : Cfg :=
  Cfg.mk (binV (fN xs k (Q + 1 * W) W 0)) (cfgD wc xs k (itemP Q W) W T C0 C1 Ps (fN xs k Q W 0)).regs

/-- The first predecessor of a covered block is covered. -/
theorem cov_first {α : Type} (kc : Nat) (C : Nat -> Nat -> Nat -> Prod Bool Nat) (J : Nat -> Bool)
    (w : List (Prod Nat α)) (j : Nat) (hcov : CovW (prP kc C) J w (j + 1)) :
    J j = true \/ Exists fun a => lk w j = some a := by
  cases e : J j with
  | true => exact Or.inl rfl
  | false => exact Or.inr (hcov j (List.Mem.head _) e)

/-- One listed item: the pc checks on cI give the end pc hypothesis on the window configuration. -/
theorem item_hpcC (xs : List (List Bool)) (k h s K : Nat) (psK : Nat -> List Bool) (nk : Nat)
    (Ps : Nat -> List Bool) (ps : List Bool) (skT : Nat -> List (Prod Nat Nat)) (d : V2) (J : Nat -> Bool)
    (w : List (Prod Nat V2)) (hw : forall e, e ∈ w -> e.2 = tv xs k (2 * h) nk Ps (pcTab xs k (2 * h) ps) skT e.1)
    (kc : Nat) (Wps : Nat -> List Bool) (T : Nat) (hTc : T <= kc) (hTn : T <= nk) (hTK : T <= K) (Q j : Nat)
    (hj : binV (fN xs k Q (2 * h) 0) = j + 1) (hW : 1 <= 2 * h)
    (hcov : CovW (prP kc (Cof xs k (2 * h) (2 * h) Wps)) J w (j + 1))
    (hall : forall j r e w', r < kc -> e < 2 ->
      LCk (tp (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h))) r e (j + 1)) (j + 1)
        (Cof xs k (2 * h) (2 * h) Wps (j + 1) r e).1 (Cof xs k (2 * h) (2 * h) Wps (j + 1) r e).2 w')
    (hfix : forall r, r < T -> forall dd, dd < 2 ->
      Exists fun f => fixC (rdL xs k (binV (rA (Wps (2 * r + dd)) (fN xs k Q (2 * h) 0))) (2 * h) []) = some f)
    (hza : forall r, r < T -> allF (rdL xs k (binV (rA (Ps r) [])) (2 * h) []) = true)
    (P1 P2 : Nat -> List Bool)
    (hl1 : forall r, (P1 r).length = (psK r).length) (hl2 : forall r, (P2 r).length = (psK r).length)
    (hv1 : forall r, Found.Pnp676.val (P1 r) = Found.Pnp676.val (psK r) + s)
    (hv2 : forall r, Found.Pnp676.val (P2 r) = Found.Pnp676.val (psK r) + s + 2 * h)
    (c : Cfg) (hc : forall r, r < T -> c.regs r = [])
    (hacc : allA xs k s (2 * h) (fN xs k Q (2 * h) 0) (itemP Q (2 * h)) (fun r => Wps (2 * r + 0))
      (fun r => Wps (2 * r + 1)) Ps psK P1 P2 P1 T = true)
    (m b : Nat) (Pg : List IIns) (hP : ClosedP Pg) (dB : List Bool)
    (hend : mnL (irunW m xs Pg b (cI (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h)))
        (Found.Pnp1486.iVals xs k h nk Ps (pcTab xs k (2 * h) ps) skT d J w kc Wps j) (binV (fN xs k Q (2 * h) 0)))
        xs k Q (2 * h) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps)).pc Pg.length =
      binV (rdL xs k (binV (rA ps (fN xs k Q (2 * h) 0))) (2 * h) []))
    (hd : binV (fN xs k Q (2 * h) 0) = binV dB + 1) (hdl : dB.length = 2 * h)
    (hst : binV (fN xs k (Q + 1 * (2 * h)) (2 * h) 0) = binV (rdL xs k (binV (rA ps dB)) (2 * h) []))
    (hle : binV (fN xs k (Q + 1 * (2 * h)) (2 * h) 0) <= Pg.length) :
    (irunW m xs Pg b (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h)))
        (Found.Pnp1486.iVals xs k h nk Ps (pcTab xs k (2 * h) ps) skT d J w kc Wps j) (j + 1))).pc =
      pcTab xs k (2 * h) ps (j + 1) /\
    (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h)))
        (Found.Pnp1486.iVals xs k h nk Ps (pcTab xs k (2 * h) ps) skT d J w kc Wps j) (j + 1)).pc =
      binV (fN xs k (Q + 1 * (2 * h)) (2 * h) 0) := by
  have hb := blk_sound xs k psK s (2 * h) K T hTK hW P1 P2 (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1))
    Ps hl1 hl2 hv1 hv2 (fN xs k Q (2 * h) 0) (itemP Q (2 * h)) c
    (Found.Pnp1486.iVals xs k h nk Ps (pcTab xs k (2 * h) ps) skT d J w kc Wps j) hc nk
    (fun r => (Cof xs k (2 * h) (2 * h) Wps (j + 1) r 0).1) (fun r => (Cof xs k (2 * h) (2 * h) Wps (j + 1) r 1).1)
    (fun r => (rdL xs k (binV (rA (Wps (2 * r + 0)) (fN xs k Q (2 * h) 0))) (2 * h) []).tail)
    (fun r => (rdL xs k (binV (rA (Wps (2 * r + 1)) (fN xs k Q (2 * h) 0))) (2 * h) []).tail)
    (fun r => (Cof xs k (2 * h) (2 * h) Wps (j + 1) r 0).2) (fun r => (Cof xs k (2 * h) (2 * h) Wps (j + 1) r 1).2)
    (Found.Pnp1486.item_ent0 xs k h s K psK nk Ps (pcTab xs k (2 * h) ps) skT d J w hw kc Wps T hTc hTn Q j hj hW
      (Found.Pnp1488.hc_cof xs k (2 * h) (2 * h) Wps kc T hTc J w j hcov)
      (Found.Pnp1489.hlck_all xs k h s K psK Wps kc T hTc hall j) hfix hza)
    (Found.Pnp1486.item_ent1 xs k h s K psK nk Ps (pcTab xs k (2 * h) ps) skT d J w hw kc Wps T hTc hTn Q j hj hW
      (Found.Pnp1488.hc_cof xs k (2 * h) (2 * h) Wps kc T hTc J w j hcov)
      (Found.Pnp1489.hlck_all xs k h s K psK Wps kc T hTc hall j) hfix hza)
    hacc
  have ev := eqv_D (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h)))
    (Found.Pnp1486.iVals xs k h nk Ps (pcTab xs k (2 * h) ps) skT d J w kc Wps j) (binV (fN xs k Q (2 * h) 0)))
    xs k (itemP Q (2 * h)) (2 * h) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps (fN xs k Q (2 * h) 0) hb
  rw [hj] at ev hend
  have hl : (fN xs k Q (2 * h) 0).length = 2 * h := Found.Pnp1339.len_rdL xs k _ (2 * h)
  have r1 := Found.Pnp1527.hpc_win m xs Pg hP b
    (cI (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h)))
      (Found.Pnp1486.iVals xs k h nk Ps (pcTab xs k (2 * h) ps) skT d J w kc Wps j) (j + 1))
      xs k Q (2 * h) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps) c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h))) k (2 * h) nk
    Ps ps skT d J w hw j (cov_first kc (Cof xs k (2 * h) (2 * h) Wps) J w j hcov)
    (prC (Cof xs k (2 * h) (2 * h) Wps (j + 1)) j kc) ev.2 (fN xs k Q (2 * h) 0) dB hl hj hend hd hdl hst hle
  have s0 := (Found.Pnp1527.pc_both m xs Pg hP b
    (cI (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h)))
      (Found.Pnp1486.iVals xs k h nk Ps (pcTab xs k (2 * h) ps) skT d J w kc Wps j) (j + 1))
      xs k Q (2 * h) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps) k (2 * h) ps (fN xs k Q (2 * h) 0) dB j hl hj hend hd hdl hst hle).2
  have wp := Found.Pnp1527.win_pc c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h))) xs k (2 * h) nk Ps
    (pcTab xs k (2 * h) ps) skT d J w hw j (cov_first kc (Cof xs k (2 * h) (2 * h) Wps) J w j hcov)
    (prC (Cof xs k (2 * h) (2 * h) Wps (j + 1)) j kc) (j + 1)
  exact ⟨r1, wp.trans s0.symm⟩

end Found.Pnp1528

#print axioms Found.Pnp1528.cov_first
#print axioms Found.Pnp1528.item_hpcC
