/-
  T330 piece 1533. found/Pnp1533 -- the value of the goal block from its checks (route (a)-2, PNP_MAP
  note 91 progress 164): tv_F2k is tv_F2 of Pnp1496 with the register count nk of F2 kept apart from
  the record index k of the table (tv_F2 used one name for both). goal_tv: for the goal block at node
  j + 1, checked as an item with the strict readouts (item_runS, Pnp1532) on the item configuration
  cI of Pnp1528, with the accepted records, the cover and universal claim checks, a closed program
  and the skeleton entry condition hsk (still a hypothesis, step (c2-c)), the table value of j + 1
  (pc cells pcTab) is its F2 value computed from the predecessor values: the pc hypothesis comes from
  item_hpcC, and the own cells are exactly the node outputs by out_F2S (Pnp1498) moved from cI to
  the window configuration (cfgD_cI, eqv_D, run_eqv).

  tv_F2k, goal_tv.
    * tv_F2k, goal_tv.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1529
import found.Pnp1532
import found.Pnp1496

namespace Found.Pnp1533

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

open Found.Pnp1528 (cI)
open Found.Pnp1498 (okOS out_F2S out_padS)
open Found.Pnp1362 (oC)
open Found.Pnp1339 (fldA)
open Found.Pnp707 (segI)
open Found.Pnp740 (nthP)
open Found.Pnp743 (rdC gLL)
open Found.Pnp731 (nthC)
open Found.Pnp1338 (decC)
open Found.Pnp1359 (lstC)
open Found.Pnp1350 (ownO)
open Found.Pnp1385 (bitsW)
open Found.Pnp1469 (bitsW_binV)
open Found.Pnp750 (skN)
open Found.Pnp690 (look)
open Found.Pnp1279 (vw)
open Found.Pnp1259 (outL)
open Found.Pnp1261 (F2)
open Found.Pnp1475 (PadO)
open Found.Pnp1479 (tvF)
open Found.Pnp1495 (gLL_eq)
open Found.Pnp746 (winCfg)

/-- tv_F2 with the register count of F2 apart from the record index of the table. -/
theorem tv_F2k (xs : List (List Bool)) (k W nk kk : Nat) (Ps : Nat -> List Bool) (pcT : Nat -> Nat)
    (skT : Nat -> List (Prod Nat Nat)) (mw : Nat) (xw : List (List Bool)) (p : List IIns) (bb sz : Nat)
    (c : Cfg) (H : Nat -> List (Prod Nat Nat)) (j : Nat) (vals : List V2) (hk : nk = kk)
    (hpc : pcT (j + 1) = (irunW mw xw p bb (winCfg c sz H (Found.Pnp752.mapFst vals) (j + 1))).pc)
    (hsk : skT (j + 1) = skN sz (fun r => (nthP (H (j + 1)) r).1 +
      ((irunW mw xw p bb (winCfg c sz H (Found.Pnp752.mapFst vals) (j + 1))).regs r).length) kk)
    (hpad : forall r, r < kk ->
      PadO (outL mw xw p bb sz c H (Found.Pnp752.mapFst vals) (j + 1) r) (tvF xs k W Ps (j + 1) r))
    (hlen : forall r, r < kk ->
      (outL mw xw p bb sz c H (Found.Pnp752.mapFst vals) (j + 1) r).length = (tvF xs k W Ps (j + 1) r).length) :
    tv xs k W nk Ps pcT skT (j + 1) = F2 mw xw p bb sz c kk H (j + 1) vals := by
  show ((pcT (j + 1), gLL (tvF xs k W Ps (j + 1)) nk), skT (j + 1)) =
    (((irunW mw xw p bb (winCfg c sz H (Found.Pnp752.mapFst vals) (j + 1))).pc,
        gLL (fun r => outL mw xw p bb sz c H (Found.Pnp752.mapFst vals) (j + 1) r) kk),
      skN sz (fun r => (nthP (H (j + 1)) r).1 +
        ((irunW mw xw p bb (winCfg c sz H (Found.Pnp752.mapFst vals) (j + 1))).regs r).length) kk)
  rw [hk, hpc, hsk,
    gLL_eq (fun r => outL mw xw p bb sz c H (Found.Pnp752.mapFst vals) (j + 1) r) (tvF xs k W Ps (j + 1)) kk hpad hlen]

/-- The goal block: its table value is its F2 value. -/
theorem goal_tv (xs : List (List Bool)) (k h s K : Nat) (psK : Nat -> List Bool) (nk : Nat)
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
    (hle : binV (fN xs k (Q + 1 * (2 * h)) (2 * h) 0) <= Pg.length)
    (psO : Nat -> List Bool)
    (hokS : forall r, r < nk -> okOS xs k (oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) (2 * h) (psO r) (Ps r) (fN xs k Q (2 * h) 0)
      ((irunW m xs Pg b (cI (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h)))
        (Found.Pnp1486.iVals xs k h nk Ps (pcTab xs k (2 * h) ps) skT d J w kc Wps j) (binV (fN xs k Q (2 * h) 0)))
        xs k Q (2 * h) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps)).regs r) = true)
    (hlo : forall r, r < nk ->
      segI (pw 2 s) (nthP ((skH s K (tbT xs k psK s (2 * h) (2 * h))) (j + 1)) r).1 * pw 2 s + binV (fldA xs k (oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) 1) =
        (nthP ((skH s K (tbT xs k psK s (2 * h) (2 * h))) (j + 1)) r).1)
    (hsrc : forall r, r < nk -> forall e, e < binV (fldA xs k (oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) 1) ->
      rdC c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h))) (Found.Pnp1486.iVals xs k h nk Ps (pcTab xs k (2 * h) ps) skT d J w kc Wps j) (j + 1) r (segI (pw 2 s) (nthP ((skH s K (tbT xs k psK s (2 * h) (2 * h))) (j + 1)) r).1 * pw 2 s + e) =
        nthC (decC (lstC xs k (2 * h) (psO r) (Ps r) (fN xs k Q (2 * h) 0))) (binV (fldA xs k (oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) 0) + e))
    (hsk : skT (j + 1) = skN (pw 2 s) (fun r => (nthP ((skH s K (tbT xs k psK s (2 * h) (2 * h))) (j + 1)) r).1 +
      ((irunW m xs Pg b (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h)))
        (Found.Pnp1486.iVals xs k h nk Ps (pcTab xs k (2 * h) ps) skT d J w kc Wps j) (j + 1))).regs r).length) nk) :
    tv xs k (2 * h) nk Ps (pcTab xs k (2 * h) ps) skT (j + 1) =
      F2 m xs Pg b (pw 2 s) c nk (skH s K (tbT xs k psK s (2 * h) (2 * h))) (j + 1)
        (look (vw d J (tv xs k (2 * h) nk Ps (pcTab xs k (2 * h) ps) skT) w) (prP kc (Cof xs k (2 * h) (2 * h) Wps) (j + 1))) := by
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
  rw [hj] at ev hokS
  have HC := Found.Pnp1528.item_hpcC xs k h s K psK nk Ps ps skT d J w hw kc Wps T hTc hTn hTK Q j hj hW hcov hall hfix hza
    P1 P2 hl1 hl2 hv1 hv2 c hc hacc m b Pg hP dB hend hd hdl hst hle
  have hl : (fN xs k Q (2 * h) 0).length = 2 * h := Found.Pnp1339.len_rdL xs k _ (2 * h)
  have bw : bitsW (2 * h) (j + 1) = fN xs k Q (2 * h) 0 := by
    have t := bitsW_binV (fN xs k Q (2 * h) 0)
    rw [hl, hj] at t; exact t
  have okW : forall r, r < nk -> okOS xs k (oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) (2 * h) (psO r) (Ps r) (fN xs k Q (2 * h) 0)
      ((irunW m xs Pg b (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h)))
        (Found.Pnp1486.iVals xs k h nk Ps (pcTab xs k (2 * h) ps) skT d J w kc Wps j) (j + 1))).regs r) = true := fun r hr => by
    have t := hokS r hr
    rw [<- Found.Pnp1529.cfgD_cI _ xs k Q (2 * h) T _ _ Ps HC.2] at t
    rw [<- (Found.Pnp1262.run_eqv m xs Pg b _ _ ev).2 r]; exact t
  have eo : forall r, r < nk -> tvF xs k (2 * h) Ps (j + 1) r = outL m xs Pg b (pw 2 s) c (skH s K (tbT xs k psK s (2 * h) (2 * h))) (Found.Pnp1486.iVals xs k h nk Ps (pcTab xs k (2 * h) ps) skT d J w kc Wps j) (j + 1) r :=
    fun r hr => by
      show decC (ownO xs k (2 * h) (Ps r) (bitsW (2 * h) (j + 1))) = _
      rw [bw]
      exact out_F2S xs k (oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) (2 * h) (psO r) (Ps r) (fN xs k Q (2 * h) 0) m xs Pg b (pw 2 s) c (skH s K (tbT xs k psK s (2 * h) (2 * h))) (Found.Pnp1486.iVals xs k h nk Ps (pcTab xs k (2 * h) ps) skT d J w kc Wps j)
        (j + 1) r (okW r hr) (hlo r hr) (hsrc r hr)
  exact tv_F2k xs k (2 * h) nk nk Ps (pcTab xs k (2 * h) ps) skT m xs Pg b (pw 2 s) c (skH s K (tbT xs k psK s (2 * h) (2 * h))) j
    (look (vw d J (tv xs k (2 * h) nk Ps (pcTab xs k (2 * h) ps) skT) w) (prP kc (Cof xs k (2 * h) (2 * h) Wps) (j + 1)))
    rfl HC.1.symm hsk (fun r hr => (out_padS _ _ (eo r hr)).1) (fun r hr => (out_padS _ _ (eo r hr)).2)

end Found.Pnp1533

#print axioms Found.Pnp1533.tv_F2k
#print axioms Found.Pnp1533.goal_tv
