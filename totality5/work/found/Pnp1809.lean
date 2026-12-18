/-
  T330 piece 1809. found/Pnp1809 -- the goal check leaves the table fact of its node (route (a)-2,
  PNP_MAP note 91 progress 466, completeness step H9d1e12g): with the hypotheses of goal_qc (Pnp1554),
  the claim count equal to the register count K, the skeleton true up to j + 1 and every node below
  j + 1 agreeing with its true value up to reads, the goal check of block j + 1 gives, for every
  register r < K, the table fact TabS (Pnp1807) of node j + 1 at its own readout fields: the claim
  decodes, the source and own cells are valid (ok_fix, ok_lst, ok_valid), the own cells decode to the
  true node value (goal_tvS, self_rep, step_true, tv_cells) and the compared source range holds the
  true cells (src_goal) (goal_qcS).

  goal_qcS.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1792
import found.Pnp1794
import found.Pnp1798
import found.Pnp1807
import found.Pnp1808

namespace Found.Pnp1809

set_option autoImplicit false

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

theorem goal_qcS (xs : List (List Bool)) (k h s K : Nat) (psK : Nat -> List Bool)
    (Ps : Nat -> List Bool) (ps : List Bool) (d : V2) (J : Nat -> Bool)
    (w : List (Prod Nat V2)) (hw : forall e, e ∈ w -> e.2 = tv xs k (2 * h) K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1)) e.1)
    (Wps : Nat -> List Bool) (T : Nat) (hTc : T <= K) (hTn : T <= K) (hTK : T <= K) (Q j : Nat)
    (hj : binV (fN xs k Q (2 * h) 0) = j + 1) (hW : 1 <= 2 * h)
    (hcov : CovW (prP K (Cof xs k (2 * h) (2 * h) Wps)) J w (j + 1))
    (hall : forall j r e w', r < K -> e < 2 ->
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
        (Found.Pnp1486.iVals xs k h K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1)) d J w K Wps j) (binV (fN xs k Q (2 * h) 0)))
        xs k Q (2 * h) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps)).pc Pg.length =
      binV (rdL xs k (binV (rA ps (fN xs k Q (2 * h) 0))) (2 * h) []))
    (hd : binV (fN xs k Q (2 * h) 0) = binV dB + 1) (hdl : dB.length = 2 * h)
    (hst : binV (fN xs k (Q + 1 * (2 * h)) (2 * h) 0) = binV (rdL xs k (binV (rA ps dB)) (2 * h) []))
    (hle : binV (fN xs k (Q + 1 * (2 * h)) (2 * h) 0) <= Pg.length)
    (psO : Nat -> List Bool)
    (hokS : forall r, r < K -> okOS xs k (oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) (2 * h) (psO r) (Ps r) (fN xs k Q (2 * h) 0)
      ((irunW m xs Pg b (cI (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h)))
        (Found.Pnp1486.iVals xs k h K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1)) d J w K Wps j) (binV (fN xs k Q (2 * h) 0)))
        xs k Q (2 * h) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps)).regs r) = true)
    (hlo : forall r, r < K ->
      segI (pw 2 s) (nthP ((skH s K (tbT xs k psK s (2 * h) (2 * h))) (j + 1)) r).1 * pw 2 s + binV (fldA xs k (oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) 1) =
        (nthP ((skH s K (tbT xs k psK s (2 * h) (2 * h))) (j + 1)) r).1)
    (hsrc : forall r, r < K -> forall e, e < binV (fldA xs k (oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) 1) ->
      rdC c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h))) (Found.Pnp1486.iVals xs k h K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1)) d J w K Wps j) (j + 1) r (segI (pw 2 s) (nthP ((skH s K (tbT xs k psK s (2 * h) (2 * h))) (j + 1)) r).1 * pw 2 s + e) =
        nthC (decC (lstC xs k (2 * h) (psO r) (Ps r) (fN xs k Q (2 * h) 0))) (binV (fldA xs k (oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) 0) + e))
    (hE : forall r, r < K -> SkEq xs k s (2 * h) (psK r) (P1 r) (P2 r) (Ps r) (fN xs k Q (2 * h) 0))
    (hsz' : m + b <= pw 2 s) (hb1 : 1 <= pw 2 s) (hokP : Found.Pnp1256.ProgOK m xs Pg K)
    (hHt : forall u, u <= j + 1 -> (skH s K (tbT xs k psK s (2 * h) (2 * h))) u = Found.Pnp1254.skT m xs Pg b (pw 2 s) c K u)
    (hTt : forall u, u < j + 1 -> Found.Pnp1786.RdV K ((tv xs k (2 * h) K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1))) u) (Found.Pnp1261.v2 m xs Pg b (pw 2 s) c K u)) :
    (forall r, r < K -> Found.Pnp1807.TabS xs k (2 * h) (psO r) (Ps r) (fN xs k Q (2 * h) 0) m xs Pg b (pw 2 s) c r (j + 1)
      (binV (fldA xs k (oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) 1)) (binV (fldA xs k (oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) 0))) := by
  have gt := Found.Pnp1548.goal_tvS xs k h s K psK Ps ps (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1)) d J w hw K Wps T hTc hTn hTK Q j hj hW hcov hall hfix hza P1 P2 hl1 hl2 hv1 hv2 c hc hacc m b Pg hP dB hend hd hdl hst hle psO hokS hlo hsrc rfl hE
  have sr := Found.Pnp1794.self_rep m xs Pg b (pw 2 s) c K (skH s K (tbT xs k psK s (2 * h) (2 * h))) d J (tv xs k (2 * h) K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1))) w (Cof xs k (2 * h) (2 * h) Wps) hall hw (j + 1) hcov gt
  have st := Found.Pnp1808.step_true m xs Pg b (pw 2 s) hsz' hb1 c K hokP (skH s K (tbT xs k psK s (2 * h) (2 * h))) (tv xs k (2 * h) K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1))) j hHt hTt sr
  have hl : (fN xs k Q (2 * h) 0).length = 2 * h := Found.Pnp1339.len_rdL xs k _ (2 * h)
  have bw : bitsW (2 * h) (j + 1) = fN xs k Q (2 * h) 0 := by
    have t := bitsW_binV (fN xs k Q (2 * h) 0)
    rw [hl, hj] at t; exact t
  intro r hr
  have tc := (Found.Pnp1798.tv_cells xs k (2 * h) K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1)) m xs Pg b (pw 2 s) c (j + 1) st).2 r hr
  have own : decC (ownO xs k (2 * h) (Ps r) (fN xs k Q (2 * h) 0)) = Found.Pnp1251.nodeV m xs Pg b (pw 2 s) c r (j + 1) := by
    rw [<- bw]; exact tc
  have sg := Found.Pnp1806.src_goal m xs Pg b (pw 2 s) hsz' hb1 c K (skH s K (tbT xs k psK s (2 * h) (2 * h))) d J (tv xs k (2 * h) K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1))) w (Cof xs k (2 * h) (2 * h) Wps) j r
    (binV (fldA xs k (oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) 1)) (binV (fldA xs k (oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) 0)) hr
    (decC (lstC xs k (2 * h) (psO r) (Ps r) (fN xs k Q (2 * h) 0))) hall hw hcov hHt hTt (hlo r hr) (hsrc r hr)
  exact ⟨Found.Pnp1807.ok_fix xs k _ (2 * h) (2 * h) (psO r) (Ps r) _ _ (hokS r hr),
    Found.Pnp1807.ok_lst xs k _ (2 * h) (2 * h) (psO r) (Ps r) _ _ (hokS r hr),
    Found.Pnp1791.ok_valid xs k _ (2 * h) (2 * h) (psO r) (Ps r) _ _ (hokS r hr), own, sg.1, sg.2⟩

end Found.Pnp1809

#print axioms Found.Pnp1809.goal_qcS
