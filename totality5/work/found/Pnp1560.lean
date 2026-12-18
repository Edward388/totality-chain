/-
  T330 piece 1560. found/Pnp1560 -- the goal block cell from the item run facts (route (a)-2,
  PNP_MAP note 91 progress 193): goal_qcR is goal_qc (Pnp1554) with the predecessor and end pc
  hypotheses in the form the strict item run item_runS (Pnp1532) gives them: the predecessor node
  bits are the pd cell read at the node, the start pc of the item configuration is the node pc and
  is read at the predecessor, and is at most the program length (hst and hle follow).

  goal_qcR.
    * goal_qcR.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1554

namespace Found.Pnp1560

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
open Found.Pnp779 (onesL)
open Found.Pnp1353 (eqB)
open Found.Pnp1283 (valW)
open Found.Pnp1285 (Qc)
open Found.Pnp1549 (accPc)

/-- The goal block cell from its checks and the acceptance compare. -/
theorem goal_qcR (xs : List (List Bool)) (k h s K : Nat) (psK : Nat -> List Bool)
    (Ps : Nat -> List Bool) (ps : List Bool) (d : V2) (J : Nat -> Bool)
    (w : List (Prod Nat V2)) (hw : forall e, e ∈ w -> e.2 = tv xs k (2 * h) K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1)) e.1)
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
    (m b : Nat) (Pg : List IIns) (hP : ClosedP Pg) (psPd : List Bool)
    (hend : mnL (irunW m xs Pg b (cI (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h)))
        (Found.Pnp1486.iVals xs k h K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1)) d J w kc Wps j) (binV (fN xs k Q (2 * h) 0)))
        xs k Q (2 * h) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps)).pc Pg.length =
      binV (rdL xs k (binV (rA ps (fN xs k Q (2 * h) 0))) (2 * h) []))
    (hd : binV (fN xs k Q (2 * h) 0) = binV (rdL xs k (binV (rA psPd (fN xs k Q (2 * h) 0))) (2 * h) []) + 1) (hdl : (rdL xs k (binV (rA psPd (fN xs k Q (2 * h) 0))) (2 * h) []).length = 2 * h)
    (hpcC : (cI (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h)))
        (Found.Pnp1486.iVals xs k h K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1)) d J w kc Wps j) (binV (fN xs k Q (2 * h) 0)))
        xs k Q (2 * h) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps).pc = binV (fN xs k (Q + 1 * (2 * h)) (2 * h) 0))
    (h5 : (cI (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h)))
        (Found.Pnp1486.iVals xs k h K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1)) d J w kc Wps j) (binV (fN xs k Q (2 * h) 0)))
        xs k Q (2 * h) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps).pc = binV (rdL xs k (binV (rA ps (rdL xs k (binV (rA psPd (fN xs k Q (2 * h) 0))) (2 * h) []))) (2 * h) []))
    (h6 : (cI (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h)))
        (Found.Pnp1486.iVals xs k h K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1)) d J w kc Wps j) (binV (fN xs k Q (2 * h) 0)))
        xs k Q (2 * h) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps).pc <= Pg.length)
    (psO : Nat -> List Bool)
    (hokS : forall r, r < K -> okOS xs k (oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) (2 * h) (psO r) (Ps r) (fN xs k Q (2 * h) 0)
      ((irunW m xs Pg b (cI (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h)))
        (Found.Pnp1486.iVals xs k h K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1)) d J w kc Wps j) (binV (fN xs k Q (2 * h) 0)))
        xs k Q (2 * h) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps)).regs r) = true)
    (hlo : forall r, r < K ->
      segI (pw 2 s) (nthP ((skH s K (tbT xs k psK s (2 * h) (2 * h))) (j + 1)) r).1 * pw 2 s + binV (fldA xs k (oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) 1) =
        (nthP ((skH s K (tbT xs k psK s (2 * h) (2 * h))) (j + 1)) r).1)
    (hsrc : forall r, r < K -> forall e, e < binV (fldA xs k (oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) 1) ->
      rdC c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h))) (Found.Pnp1486.iVals xs k h K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1)) d J w kc Wps j) (j + 1) r (segI (pw 2 s) (nthP ((skH s K (tbT xs k psK s (2 * h) (2 * h))) (j + 1)) r).1 * pw 2 s + e) =
        nthC (decC (lstC xs k (2 * h) (psO r) (Ps r) (fN xs k Q (2 * h) 0))) (binV (fldA xs k (oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) 0) + e))
    (hE : forall r, r < K -> SkEq xs k s (2 * h) (psK r) (P1 r) (P2 r) (Ps r) (fN xs k Q (2 * h) 0))
    (a N : Nat) (ha : j + 1 = N -> eqB (onesL (binV (rdL xs k (binV (rA ps (fN xs k Q (2 * h) 0))) (2 * h) []))) (onesL a) = true) :
    Qc (F2 m xs Pg b (pw 2 s) c K (skH s K (tbT xs k psK s (2 * h) (2 * h)))) J (tv xs k (2 * h) K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1))) (skH s K (tbT xs k psK s (2 * h) (2 * h))) (accPc a) N (j + 1)
      (valW d (prP kc (Cof xs k (2 * h) (2 * h) Wps)) (F2 m xs Pg b (pw 2 s) c K (skH s K (tbT xs k psK s (2 * h) (2 * h)))) J (tv xs k (2 * h) K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1))) w (j + 1)) (look (vw d J (tv xs k (2 * h) K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1))) w) ((prP kc (Cof xs k (2 * h) (2 * h) Wps)) (j + 1))) :=
  Found.Pnp1554.goal_qc xs k h s K psK Ps ps d J w hw kc Wps T hTc hTn hTK Q j hj hW hcov hall hfix hza P1 P2 hl1 hl2 hv1 hv2 c hc hacc m b Pg hP (rdL xs k (binV (rA psPd (fN xs k Q (2 * h) 0))) (2 * h) []) hend hd hdl (hpcC.symm.trans h5) (hpcC ▸ h6) psO hokS hlo hsrc hE a N ha

end Found.Pnp1560

#print axioms Found.Pnp1560.goal_qcR
