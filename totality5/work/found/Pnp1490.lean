/-
  T330 piece 1490. found/Pnp1490 -- soundness of one listed item with the claim hypotheses taken
  from the checks (route (a)-2, PNP_MAP note 91 progress 117): Pnp1439.item_sound asks for the record
  conditions e0 / e1 of every record r < T. With the claim entries C0 r = Wps (2 r), C1 r = Wps (2 r + 1)
  of the item at node j + 1, the value list iVals of Pnp1486 and width W = 2 h, they come from
  Pnp1486.item_ent0 / item_ent1, whose hypotheses hc and hlck are supplied by the cover condition of
  block j + 1 (Pnp1488.hc_cof) and the universal claim check (Pnp1489.hlck_all). item_soundC: then
  the readout checked on the decoded configuration passes on the window configuration of the block.

  item_soundC.
    * item_soundC.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1489
import found.Pnp1439

namespace Found.Pnp1490

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp752 (V2)
open Found.Pnp1179 (pw)
open Found.Pnp1237 (irunW)
open Found.Pnp1279 (lk CovW)
open Found.Pnp1286 (LCk)
open Found.Pnp1287 (prP tp)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1354 (allF)
open Found.Pnp1357 (fixC)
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

/-- One listed item at node j + 1: accepted records, the cover condition and the universal claim check
    make the checked readout pass on the window configuration of the block. -/
theorem item_soundC (xs : List (List Bool)) (k h s K : Nat) (psK : Nat -> List Bool) (nk : Nat)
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
    (m b : Nat) (Pg : List IIns) (psO psG : Nat -> List Bool) (r : Nat)
    (hok : okOC xs k (oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) (2 * h) (psO r) (psG r)
      (fN xs k Q (2 * h) 0)
      ((irunW m xs Pg b (cfgD (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h)))
          (Found.Pnp1486.iVals xs k h nk Ps pcT skT d J w kc Wps j) (binV (fN xs k Q (2 * h) 0)))
        xs k (itemP Q (2 * h)) (2 * h) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps
        (fN xs k Q (2 * h) 0))).regs r) = true) :
    okOC xs k (oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) (2 * h) (psO r) (psG r)
      (fN xs k Q (2 * h) 0)
      ((irunW m xs Pg b (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h)))
        (Found.Pnp1486.iVals xs k h nk Ps pcT skT d J w kc Wps j) (binV (fN xs k Q (2 * h) 0)))).regs r) = true :=
  Found.Pnp1439.item_sound xs k psK s (2 * h) K T hTK hW P1 P2 (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1))
    Ps hl1 hl2 hv1 hv2 Q c (Found.Pnp1486.iVals xs k h nk Ps pcT skT d J w kc Wps j) hc nk
    (fun r => (Cof xs k (2 * h) (2 * h) Wps (j + 1) r 0).1) (fun r => (Cof xs k (2 * h) (2 * h) Wps (j + 1) r 1).1)
    (fun r => (rdL xs k (binV (rA (Wps (2 * r + 0)) (fN xs k Q (2 * h) 0))) (2 * h) []).tail)
    (fun r => (rdL xs k (binV (rA (Wps (2 * r + 1)) (fN xs k Q (2 * h) 0))) (2 * h) []).tail)
    (fun r => (Cof xs k (2 * h) (2 * h) Wps (j + 1) r 0).2) (fun r => (Cof xs k (2 * h) (2 * h) Wps (j + 1) r 1).2)
    (Found.Pnp1486.item_ent0 xs k h s K psK nk Ps pcT skT d J w hw kc Wps T hTc hTn Q j hj hW
      (Found.Pnp1488.hc_cof xs k (2 * h) (2 * h) Wps kc T hTc J w j hcov)
      (Found.Pnp1489.hlck_all xs k h s K psK Wps kc T hTc hall j) hfix hza)
    (Found.Pnp1486.item_ent1 xs k h s K psK nk Ps pcT skT d J w hw kc Wps T hTc hTn Q j hj hW
      (Found.Pnp1488.hc_cof xs k (2 * h) (2 * h) Wps kc T hTc J w j hcov)
      (Found.Pnp1489.hlck_all xs k h s K psK Wps kc T hTc hall j) hfix hza)
    hacc m b Pg psO psG r hok

end Found.Pnp1490

#print axioms Found.Pnp1490.item_soundC
