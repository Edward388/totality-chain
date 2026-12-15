/-
  T330 piece 1548. found/Pnp1548 -- the goal block value with the skeleton entry check (route (a)-2,
  PNP_MAP note 91 progress 181, step (c2-c)): goal_tvS is goal_tv (Pnp1533) with the register count of
  F2 equal to the skeleton width K and the hypothesis hsk replaced by what the entry check gives: the
  table skeleton skT is the skeleton of the table one node on (skT (j + 1) = skH (j + 2)), and the
  entry equations SkEq of every register r < K at the node hold (the passed check sk_block, Pnp1547).
  The own slot is the node output (out_F2S, Pnp1498), so sk_hsk (Pnp1545) gives hsk.

  goal_tvS.
    * goal_tvS.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1533
import found.Pnp1545

namespace Found.Pnp1548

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
open Found.Pnp1543 (SkEq)
open Found.Pnp1289 (rdL)

/-- The goal block with the passed skeleton entry check: its table value is its F2 value. -/
theorem goal_tvS (xs : List (List Bool)) (k h s K : Nat) (psK : Nat -> List Bool)
    (Ps : Nat -> List Bool) (ps : List Bool) (skT : Nat -> List (Prod Nat Nat)) (d : V2) (J : Nat -> Bool)
    (w : List (Prod Nat V2)) (hw : forall e, e ∈ w -> e.2 = tv xs k (2 * h) K Ps (pcTab xs k (2 * h) ps) skT e.1)
    (kc : Nat) (Wps : Nat -> List Bool) (T : Nat) (hTc : T <= kc) (hTn : T <= K) (hTK : T <= K) (Q j : Nat)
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
        (Found.Pnp1486.iVals xs k h K Ps (pcTab xs k (2 * h) ps) skT d J w kc Wps j) (binV (fN xs k Q (2 * h) 0)))
        xs k Q (2 * h) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps)).pc Pg.length =
      binV (rdL xs k (binV (rA ps (fN xs k Q (2 * h) 0))) (2 * h) []))
    (hd : binV (fN xs k Q (2 * h) 0) = binV dB + 1) (hdl : dB.length = 2 * h)
    (hst : binV (fN xs k (Q + 1 * (2 * h)) (2 * h) 0) = binV (rdL xs k (binV (rA ps dB)) (2 * h) []))
    (hle : binV (fN xs k (Q + 1 * (2 * h)) (2 * h) 0) <= Pg.length)
    (psO : Nat -> List Bool)
    (hokS : forall r, r < K -> okOS xs k (oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) (2 * h) (psO r) (Ps r) (fN xs k Q (2 * h) 0)
      ((irunW m xs Pg b (cI (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h)))
        (Found.Pnp1486.iVals xs k h K Ps (pcTab xs k (2 * h) ps) skT d J w kc Wps j) (binV (fN xs k Q (2 * h) 0)))
        xs k Q (2 * h) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps)).regs r) = true)
    (hlo : forall r, r < K ->
      segI (pw 2 s) (nthP ((skH s K (tbT xs k psK s (2 * h) (2 * h))) (j + 1)) r).1 * pw 2 s + binV (fldA xs k (oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) 1) =
        (nthP ((skH s K (tbT xs k psK s (2 * h) (2 * h))) (j + 1)) r).1)
    (hsrc : forall r, r < K -> forall e, e < binV (fldA xs k (oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) 1) ->
      rdC c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h))) (Found.Pnp1486.iVals xs k h K Ps (pcTab xs k (2 * h) ps) skT d J w kc Wps j) (j + 1) r (segI (pw 2 s) (nthP ((skH s K (tbT xs k psK s (2 * h) (2 * h))) (j + 1)) r).1 * pw 2 s + e) =
        nthC (decC (lstC xs k (2 * h) (psO r) (Ps r) (fN xs k Q (2 * h) 0))) (binV (fldA xs k (oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) 0) + e))
    (hskT : skT (j + 1) = skH s K (tbT xs k psK s (2 * h) (2 * h)) (j + 1 + 1))
    (hE : forall r, r < K -> SkEq xs k s (2 * h) (psK r) (P1 r) (P2 r) (Ps r) (fN xs k Q (2 * h) 0)) :
    tv xs k (2 * h) K Ps (pcTab xs k (2 * h) ps) skT (j + 1) =
      F2 m xs Pg b (pw 2 s) c K (skH s K (tbT xs k psK s (2 * h) (2 * h))) (j + 1)
        (look (vw d J (tv xs k (2 * h) K Ps (pcTab xs k (2 * h) ps) skT) w) (prP kc (Cof xs k (2 * h) (2 * h) Wps) (j + 1))) := by
  have hb := blk_sound xs k psK s (2 * h) K T hTK hW P1 P2 (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1))
    Ps hl1 hl2 hv1 hv2 (fN xs k Q (2 * h) 0) (itemP Q (2 * h)) c
    (Found.Pnp1486.iVals xs k h K Ps (pcTab xs k (2 * h) ps) skT d J w kc Wps j) hc K
    (fun r => (Cof xs k (2 * h) (2 * h) Wps (j + 1) r 0).1) (fun r => (Cof xs k (2 * h) (2 * h) Wps (j + 1) r 1).1)
    (fun r => (rdL xs k (binV (rA (Wps (2 * r + 0)) (fN xs k Q (2 * h) 0))) (2 * h) []).tail)
    (fun r => (rdL xs k (binV (rA (Wps (2 * r + 1)) (fN xs k Q (2 * h) 0))) (2 * h) []).tail)
    (fun r => (Cof xs k (2 * h) (2 * h) Wps (j + 1) r 0).2) (fun r => (Cof xs k (2 * h) (2 * h) Wps (j + 1) r 1).2)
    (Found.Pnp1486.item_ent0 xs k h s K psK K Ps (pcTab xs k (2 * h) ps) skT d J w hw kc Wps T hTc hTn Q j hj hW
      (Found.Pnp1488.hc_cof xs k (2 * h) (2 * h) Wps kc T hTc J w j hcov)
      (Found.Pnp1489.hlck_all xs k h s K psK Wps kc T hTc hall j) hfix hza)
    (Found.Pnp1486.item_ent1 xs k h s K psK K Ps (pcTab xs k (2 * h) ps) skT d J w hw kc Wps T hTc hTn Q j hj hW
      (Found.Pnp1488.hc_cof xs k (2 * h) (2 * h) Wps kc T hTc J w j hcov)
      (Found.Pnp1489.hlck_all xs k h s K psK Wps kc T hTc hall j) hfix hza)
    hacc
  have ev := eqv_D (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h)))
    (Found.Pnp1486.iVals xs k h K Ps (pcTab xs k (2 * h) ps) skT d J w kc Wps j) (binV (fN xs k Q (2 * h) 0)))
    xs k (itemP Q (2 * h)) (2 * h) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps (fN xs k Q (2 * h) 0) hb
  rw [hj] at ev hokS
  have HC := Found.Pnp1528.item_hpcC xs k h s K psK K Ps ps skT d J w hw kc Wps T hTc hTn hTK Q j hj hW hcov hall hfix hza
    P1 P2 hl1 hl2 hv1 hv2 c hc hacc m b Pg hP dB hend hd hdl hst hle
  have hl : (fN xs k Q (2 * h) 0).length = 2 * h := Found.Pnp1339.len_rdL xs k _ (2 * h)
  have bw : bitsW (2 * h) (j + 1) = fN xs k Q (2 * h) 0 := by
    have t := bitsW_binV (fN xs k Q (2 * h) 0)
    rw [hl, hj] at t; exact t
  have okW : forall r, r < K -> okOS xs k (oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) (2 * h) (psO r) (Ps r) (fN xs k Q (2 * h) 0)
      ((irunW m xs Pg b (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h)))
        (Found.Pnp1486.iVals xs k h K Ps (pcTab xs k (2 * h) ps) skT d J w kc Wps j) (j + 1))).regs r) = true := fun r hr => by
    have t := hokS r hr
    rw [<- Found.Pnp1529.cfgD_cI _ xs k Q (2 * h) T _ _ Ps HC.2] at t
    rw [<- (Found.Pnp1262.run_eqv m xs Pg b _ _ ev).2 r]; exact t
  have eo : forall r, r < K -> tvF xs k (2 * h) Ps (j + 1) r = outL m xs Pg b (pw 2 s) c (skH s K (tbT xs k psK s (2 * h) (2 * h))) (Found.Pnp1486.iVals xs k h K Ps (pcTab xs k (2 * h) ps) skT d J w kc Wps j) (j + 1) r :=
    fun r hr => by
      show decC (ownO xs k (2 * h) (Ps r) (bitsW (2 * h) (j + 1))) = _
      rw [bw]
      exact out_F2S xs k (oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) (2 * h) (psO r) (Ps r) (fN xs k Q (2 * h) 0) m xs Pg b (pw 2 s) c (skH s K (tbT xs k psK s (2 * h) (2 * h))) (Found.Pnp1486.iVals xs k h K Ps (pcTab xs k (2 * h) ps) skT d J w kc Wps j)
        (j + 1) r (okW r hr) (hlo r hr) (hsrc r hr)
  have own : forall r, r < K -> decC (rdL xs k (binV (rA (Ps r) (fN xs k Q (2 * h) 0))) (2 * h) []) =
      outL m xs Pg b (pw 2 s) c (skH s K (tbT xs k psK s (2 * h) (2 * h))) (Found.Pnp1486.iVals xs k h K Ps (pcTab xs k (2 * h) ps) skT d J w kc Wps j) (j + 1) r :=
    fun r hr => out_F2S xs k (oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) (2 * h) (psO r) (Ps r) (fN xs k Q (2 * h) 0) m xs Pg b (pw 2 s) c (skH s K (tbT xs k psK s (2 * h) (2 * h))) (Found.Pnp1486.iVals xs k h K Ps (pcTab xs k (2 * h) ps) skT d J w kc Wps j)
        (j + 1) r (okW r hr) (hlo r hr) (hsrc r hr)
  have hsk : skT (j + 1) = skN (pw 2 s) (fun r => (nthP ((skH s K (tbT xs k psK s (2 * h) (2 * h))) (j + 1)) r).1 +
      ((irunW m xs Pg b (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h)))
        (Found.Pnp1486.iVals xs k h K Ps (pcTab xs k (2 * h) ps) skT d J w kc Wps j) (j + 1))).regs r).length) K := by
    rw [hskT]
    exact Found.Pnp1545.sk_hsk xs k psK s (2 * h) K j P1 P2 Ps (fN xs k Q (2 * h) 0) hj m xs Pg b c
      (Found.Pnp1486.iVals xs k h K Ps (pcTab xs k (2 * h) ps) skT d J w kc Wps j)
      (fun r _ => hl1 r) (fun r _ => hl2 r) (fun r _ => hv1 r) (fun r _ => hv2 r) hE own
  exact Found.Pnp1533.tv_F2k xs k (2 * h) K K Ps (pcTab xs k (2 * h) ps) skT m xs Pg b (pw 2 s) c (skH s K (tbT xs k psK s (2 * h) (2 * h))) j
    (look (vw d J (tv xs k (2 * h) K Ps (pcTab xs k (2 * h) ps) skT) w) (prP kc (Cof xs k (2 * h) (2 * h) Wps) (j + 1)))
    rfl HC.1.symm hsk (fun r hr => (out_padS _ _ (eo r hr)).1) (fun r hr => (out_padS _ _ (eo r hr)).2)

end Found.Pnp1548

#print axioms Found.Pnp1548.goal_tvS
