/-
  T330 piece 1491. found/Pnp1491 -- one listed item gives the padding hypothesis from the checks
  (route (a)-2, PNP_MAP note 91 progress 118): Pnp1480.item_hW turns passed readouts on the window
  configuration of the block into "the table value tv of node j + 1 agrees with F2 at j + 1 up to
  padding" (the hypothesis hW of Pnp1476.pad_ind). Pnp1490.item_soundC gives those passed readouts,
  register by register, from the readouts checked on the decoded configuration together with the
  record, cover and universal claim checks. item_hWC joins the two, with the predecessor values
  vals = look (vw d J tv w) (prP kc Cof (j + 1)) (so that mapFst vals is the value list iVals),
  slot table psG = Ps and the block field jv = fN xs k Q (2 h) 0 of width 2 h.

  item_hWC.
    * item_hWC.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1490
import found.Pnp1480

namespace Found.Pnp1491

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

/-- One listed item at node j + 1: the checks give the padding hypothesis of pad_ind for this item. -/
theorem item_hWC (xs : List (List Bool)) (k h s K : Nat) (psK : Nat -> List Bool) (nk : Nat)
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
    (m b : Nat) (Pg : List IIns) (psO : Nat -> List Bool) (kk : Nat)
    (hokD : forall r, r < kk ->
      okOC xs k (oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) (2 * h) (psO r) (Ps r)
        (fN xs k Q (2 * h) 0)
        ((irunW m xs Pg b (cfgD (winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h)))
            (mapFst (look (vw d J (tv xs k (2 * h) nk Ps pcT skT) w) (prP kc (Cof xs k (2 * h) (2 * h) Wps) (j + 1))))
            (binV (fN xs k Q (2 * h) 0)))
          xs k (itemP Q (2 * h)) (2 * h) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps
          (fN xs k Q (2 * h) 0))).regs r) = true)
    (hlo : forall r, r < kk ->
      segI (pw 2 s) (nthP (skH s K (tbT xs k psK s (2 * h) (2 * h)) (binV (fN xs k Q (2 * h) 0))) r).1 * pw 2 s +
        binV (fldA xs k (oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) 1) =
      (nthP (skH s K (tbT xs k psK s (2 * h) (2 * h)) (binV (fN xs k Q (2 * h) 0))) r).1)
    (hsrc : forall r, r < kk -> forall e, e < binV (fldA xs k (oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) 1) ->
      rdC c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h)))
          (mapFst (look (vw d J (tv xs k (2 * h) nk Ps pcT skT) w) (prP kc (Cof xs k (2 * h) (2 * h) Wps) (j + 1))))
          (binV (fN xs k Q (2 * h) 0)) r
          (segI (pw 2 s) (nthP (skH s K (tbT xs k psK s (2 * h) (2 * h)) (binV (fN xs k Q (2 * h) 0))) r).1 * pw 2 s + e) =
        nthC (decC (lstC xs k (2 * h) (psO r) (Ps r) (fN xs k Q (2 * h) 0)))
          (binV (fldA xs k (oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) 0) + e))
    (hpc : (irunW m xs Pg b (winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h)))
        (mapFst (look (vw d J (tv xs k (2 * h) nk Ps pcT skT) w) (prP kc (Cof xs k (2 * h) (2 * h) Wps) (j + 1))))
        (j + 1))).pc = pcT (j + 1)) :
    PadV (F2 m xs Pg b (pw 2 s) c kk (skH s K (tbT xs k psK s (2 * h) (2 * h))) (j + 1)
        (look (vw d J (tv xs k (2 * h) nk Ps pcT skT) w) (prP kc (Cof xs k (2 * h) (2 * h) Wps) (j + 1)))).1
      (tv xs k (2 * h) kk Ps pcT skT (j + 1)).1 :=
  Found.Pnp1480.item_hW xs k (2 * h) m xs Pg b (pw 2 s) c kk (skH s K (tbT xs k psK s (2 * h) (2 * h)))
    (look (vw d J (tv xs k (2 * h) nk Ps pcT skT) w) (prP kc (Cof xs k (2 * h) (2 * h) Wps) (j + 1)))
    j (fN xs k Q (2 * h) 0) hj (Found.Pnp1339.len_rdL xs k _ _)
    (fun r => oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) r) psO Ps pcT skT
    (fun r hr => Found.Pnp1490.item_soundC xs k h s K psK nk Ps pcT skT d J w hw kc Wps T hTc hTn hTK Q j hj hW
      hcov hall hfix hza P1 P2 hl1 hl2 hv1 hv2 c hc hacc m b Pg psO Ps r (hokD r hr))
    hlo hsrc hpc

end Found.Pnp1491

#print axioms Found.Pnp1491.item_hWC
