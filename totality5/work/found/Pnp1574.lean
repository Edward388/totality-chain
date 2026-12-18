/-
  T330 piece 1574. found/Pnp1574 -- the padding hypothesis of one item with hlo and hsrc from table
  compares (route (a)-2, PNP_MAP note 91 progress 209, step (c3)): item_hWC (Pnp1491) with the readout
  claim slots psO r = Wps (2 r + 0), kk <= T, and its hypotheses hlo and hsrc replaced by the two
  compares the checker makes on the table: the count field of each readout equal (eqV) to the low bits
  of the skeleton cell (cnt_hlo, Pnp1562) and, when the claim is set, the source field plus 2^s times
  the high field of the claimed cell equal to 2^s times the high field of the cell of the node
  (item_hsrc, Pnp1573).

  item_hWS.
    * item_hWS.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1573
import found.Pnp1491

namespace Found.Pnp1574

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp690 (look)
open Found.Pnp731 (nthC)
open Found.Pnp752 (V2 mapFst)
open Found.Pnp1179 (pw)
open Found.Pnp1237 (irunW)
open Found.Pnp1279 (lk vw CovW)
open Found.Pnp1286 (LCk)
open Found.Pnp1287 (prP tp)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1338 (decC)
open Found.Pnp1339 (fldA)
open Found.Pnp1354 (allF)
open Found.Pnp1357 (fixC)
open Found.Pnp1359 (lstC)
open Found.Pnp1361 (okOC)
open Found.Pnp1362 (oC)
open Found.Pnp1387 (skH)
open Found.Pnp1415 (tbT)
open Found.Pnp1430 (fN)
open Found.Pnp1431 (allA)
open Found.Pnp1433 (cfgD)
open Found.Pnp1437 (itemP)
open Found.Pnp1471 (Cof)
open Found.Pnp1479 (tv)
open Found.Pnp743 (rdC)
open Found.Pnp740 (nthP)
open Found.Pnp707 (segI)
open Found.Pnp746 (winCfg)
open Found.Pnp1261 (F2)
open Found.Pnp1475 (PadV)
open Found.Pnp1415 (cPos)
open Found.Pnp1535 (eqV)

/-- item_hWC with hlo and hsrc from the count and offset compares. -/
theorem item_hWS (xs : List (List Bool)) (k h s K : Nat) (psK : Nat -> List Bool) (nk : Nat)
    (Ps : Nat -> List Bool) (pcT : Nat -> Nat) (skT : Nat -> List (Prod Nat Nat)) (d : V2) (J : Nat -> Bool)
    (w : List (Prod Nat V2)) (hw : forall e, e ∈ w -> e.2 = tv xs k (2 * h) nk Ps pcT skT e.1)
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
    (m b : Nat) (Pg : List IIns) (kk : Nat) (hkT : kk <= T)
    (hokD : forall r, r < kk ->
      okOC xs k (oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) (2 * h) (Wps (2 * r + 0)) (Ps r)
        (fN xs k Q (2 * h) 0)
        ((irunW m xs Pg b (cfgD (winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h)))
            (mapFst (look (vw d J (tv xs k (2 * h) nk Ps pcT skT) w) (prP kc (Cof xs k (2 * h) (2 * h) Wps) (j + 1))))
            (binV (fN xs k Q (2 * h) 0)))
          xs k (itemP Q (2 * h)) (2 * h) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps
          (fN xs k Q (2 * h) 0))).regs r) = true)
    (hcnt : forall r, r < T -> eqV (fldA xs k (oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) 1)
      (rdL xs k (cPos psK (j + 1) r) s []) = true)
    (hoffc : forall r, r < T -> (Cof xs k (2 * h) (2 * h) Wps (j + 1) r 0).1 = true ->
      binV (fldA xs k (oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) 0) +
          pw 2 s * binV (tbT xs k psK s (2 * h) (2 * h) (Cof xs k (2 * h) (2 * h) Wps (j + 1) r 0).2 r).2.1 =
        pw 2 s * binV (tbT xs k psK s (2 * h) (2 * h) (j + 1) r).2.1)
    (hpc : (irunW m xs Pg b (winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h)))
        (mapFst (look (vw d J (tv xs k (2 * h) nk Ps pcT skT) w) (prP kc (Cof xs k (2 * h) (2 * h) Wps) (j + 1))))
        (j + 1))).pc = pcT (j + 1)) :
    PadV (F2 m xs Pg b (pw 2 s) c kk (skH s K (tbT xs k psK s (2 * h) (2 * h))) (j + 1)
        (look (vw d J (tv xs k (2 * h) nk Ps pcT skT) w) (prP kc (Cof xs k (2 * h) (2 * h) Wps) (j + 1)))).1
      (tv xs k (2 * h) kk Ps pcT skT (j + 1)).1 :=
  Found.Pnp1491.item_hWC xs k h s K psK nk Ps pcT skT d J w hw kc Wps T hTc hTn hTK Q j hj hW hcov hall hfix hza
    P1 P2 hl1 hl2 hv1 hv2 c hc hacc m b Pg (fun r => Wps (2 * r + 0)) kk hokD
    (fun r hr => by
      rw [hj]
      exact Found.Pnp1562.cnt_hlo xs k psK s (2 * h) K (j + 1) r _ (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hr hkT) hTK)
        (hcnt r (Nat.lt_of_lt_of_le hr hkT)))
    (fun r hr => Found.Pnp1573.item_hsrc xs k h s K psK nk Ps pcT skT d J w hw kc Wps T hTc hTn hTK Q j hj hW hcov hall
      hfix hza c hc (fun r => oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) r) hcnt hoffc r (Nat.lt_of_lt_of_le hr hkT))
    hpc

end Found.Pnp1574

#print axioms Found.Pnp1574.item_hWS
