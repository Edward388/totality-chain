/-
  T330 piece 1364. found/Pnp1364 -- what a passed block check means (route (a)-2, step (viii),
  PNP_MAP note 91 progress 57, part (v)). win_claim: when the four fields of a load record are the
  skips and counts of the skeleton (the hypotheses of Pnp1348.load_winP) and the two lists read
  through the claim table decode to the source lists of the predecessor values followed by none
  cells, the loaded register winC is register r of winCfg (Pnp746). out_claim: when okOC holds, the
  own slot of register r decodes to the node value fL f lo' (n + |u|) followed by none cells, for any
  f that agrees with the claimed source list on the n read cells and with the final register u after
  them (Pnp1347.chkP_ok). andR: the right part of a true conjunction).

  andR, win_claim, out_claim.
    * win_claim, out_claim.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1363
import found.Pnp1348

namespace Found.Pnp1364

open Found.Pnp20 (Cfg)
open Found.Pnp774 (binV)
open Found.Pnp731 (nthC)
open Found.Pnp672 (cellB)
open Found.Pnp749 (fL)
open Found.Pnp1294 (rA)
open Found.Pnp1318 (dropC decL)
open Found.Pnp1338 (decC)
open Found.Pnp1339 (fldA)
open Found.Pnp1346 (nN appO okCP)
open Found.Pnp1350 (ownO)
open Found.Pnp1359 (lstC)
open Found.Pnp1360 (winC)
open Found.Pnp1361 (okOC)
open Found.Pnp743 (Val)

theorem andR (a b : Bool) (h : (a && b) = true) : b = true := by
  cases a with
  | false => exact nomatch h
  | true => exact h

/-- A load through the claim table gives the window register. -/
theorem win_claim (xs : List (List Bool)) (k pos w W : Nat) (psC0 psC1 ps jv : List Bool)
    (c : Cfg) (b : Nat) (hb : 1 <= b) (H : Nat -> List (Prod Nat Nat)) (vals : List Val) (wn r : Nat)
    (hc : c.regs r = []) (j0 j1 : Nat)
    (hk0 : binV (fldA xs k pos w 0) = (Found.Pnp740.nthP (H wn) r).1 - Found.Pnp1320.srcK b H wn r 0)
    (hk1 : binV (fldA xs k pos w 2) =
      (Found.Pnp707.segI b (Found.Pnp740.nthP (H wn) r).1 + 1) * b - Found.Pnp1320.srcK b H wn r 1)
    (hl0 : decC (lstC xs k W psC0 ps jv) = appO (Found.Pnp1320.srcL b H vals wn r 0) (nN j0))
    (hl1 : decC (lstC xs k W psC1 ps jv) = appO (Found.Pnp1320.srcL b H vals wn r 1) (nN j1))
    (hn : binV (fldA xs k pos w 1) + binV (fldA xs k pos w 3) = (Found.Pnp740.nthP (H wn) r).2)
    (h1 : (Found.Pnp740.nthP (H wn) r).1 + binV (fldA xs k pos w 1) <=
      (Found.Pnp707.segI b (Found.Pnp740.nthP (H wn) r).1 + 1) * b)
    (h2 : 0 < binV (fldA xs k pos w 3) -> (Found.Pnp740.nthP (H wn) r).1 + binV (fldA xs k pos w 1) =
      (Found.Pnp707.segI b (Found.Pnp740.nthP (H wn) r).1 + 1) * b)
    (h3 : binV (fldA xs k pos w 3) <= b) :
    winC xs k pos w W psC0 psC1 ps jv = (Found.Pnp746.winCfg c b H vals wn).regs r :=
  Found.Pnp1348.load_winP c b hb H vals wn r hc (fldA xs k pos w 0) (fldA xs k pos w 1) (fldA xs k pos w 2)
    (fldA xs k pos w 3) _ _ j0 j1 hk0 hk1 hl0 hl1 hn h1 h2 h3

/-- A passed readout through the claim table: the own slot is the node value padded with none cells. -/
theorem out_claim (xs : List (List Bool)) (k pos w W : Nat) (psC ps jv u : List Bool)
    (hok : okOC xs k pos w W psC ps jv u = true) (f : Nat -> Option Bool) (lo' : Nat)
    (h1 : forall e, e < binV (fldA xs k pos w 1) ->
      f (lo' + e) = nthC (decC (lstC xs k W psC ps jv)) (binV (fldA xs k pos w 0) + e))
    (h2 : forall e, e < u.length -> f (lo' + binV (fldA xs k pos w 1) + e) = cellB u e) :
    Exists fun k' => decC (ownO xs k W ps jv) = appO (fL f lo' (binV (fldA xs k pos w 1) + u.length)) (nN k') :=
  Found.Pnp1347.chkP_ok f lo' (binV (fldA xs k pos w 1)) (binV (fldA xs k pos w 0)) _ _ u h1 h2 (andR _ _ hok)

end Found.Pnp1364

#print axioms Found.Pnp1364.andR
#print axioms Found.Pnp1364.win_claim
#print axioms Found.Pnp1364.out_claim
