/-
  T330 piece 1383. found/Pnp1383 -- the window field check (route (a)-2, step (viii), PNP_MAP note 91
  progress 71): winOk joins the first skip check (skOk0, Pnp1381), the second skip check (skOk1,
  Pnp1380) and the count check (cntOk, Pnp1382) of one register window. fld_win: an accepted check,
  with the claim flags meaning no source or a source segment starting at the segment of the given
  source starts, the length field the window length and lo = low + 2^s hi, makes the loaded window
  of the checker the register of the window configuration (load_winQ, Pnp1379)).

  winOk; fld_win.
    * winOk; fld_win.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1382

namespace Found.Pnp1383

open Found.Pnp20 (Cfg)
open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp707 (segI)
open Found.Pnp743 (Val)
open Found.Pnp740 (nthP)
open Found.Pnp1294 (rA)
open Found.Pnp1318 (dropC decL)
open Found.Pnp1346 (nN appO)
open Found.Pnp1320 (srcV srcL srcK)
open Found.Pnp1380 (andT skOk1)
open Found.Pnp1381 (skOk0)
open Found.Pnp1382 (cntOk)

def winOk (fl0 fl1 : Bool) (low hi hi0 hi1 k0 k1 n1 n2 g g3 lb : List Bool) (d0 d1 : Bool) : Bool :=
  skOk0 fl0 hi0 hi k0 low d0 && skOk1 fl1 hi hi1 k1 d1 low.length && cntOk low n1 n2 g g3 lb low.length

/-- An accepted window field check loads the register of the window configuration. -/
theorem fld_win (c : Cfg) (H : Nat -> List (Prod Nat Nat)) (vals : List Val) (w r : Nat) (hc : c.regs r = [])
    (fl0 fl1 : Bool) (low hi low0 hi0 low1 hi1 k0 k1 n1 n2 g g3 lb : List Bool) (d0 d1 : Bool)
    (l0 l1 : List (Option Bool)) (j0 j1 : Nat)
    (hok : winOk fl0 fl1 low hi hi0 hi1 k0 k1 n1 n2 g g3 lb d0 d1 = true)
    (hfl0 : fl0 = false -> srcV (pw 2 low.length) H w r 0 = none)
    (hfl1 : fl1 = false -> srcV (pw 2 low.length) H w r 1 = none)
    (hst0 : fl0 = true -> srcK (pw 2 low.length) H w r 0 =
      segI (pw 2 low.length) (binV low0 + pw 2 low.length * binV hi0) * pw 2 low.length)
    (hst1 : fl1 = true -> srcK (pw 2 low.length) H w r 1 =
      segI (pw 2 low.length) (binV low1 + pw 2 low.length * binV hi1) * pw 2 low.length)
    (hl0' : low0.length = low.length) (hl1' : low1.length = low.length)
    (hlb : binV lb = (nthP (H w) r).2) (hlo : (nthP (H w) r).1 = binV low + pw 2 low.length * binV hi)
    (hl0 : l0 = appO (srcL (pw 2 low.length) H vals w r 0) (nN j0))
    (hl1 : l1 = appO (srcL (pw 2 low.length) H vals w r 1) (nN j1)) :
    rA (decL (binV n2) (dropC (binV k1) l1)) (rA (decL (binV n1) (dropC (binV k0) l0)) []) =
      (Found.Pnp746.winCfg c (pw 2 low.length) H vals w).regs r := by
  have a1 := andT _ _ hok
  have a2 := andT _ _ a1.1
  have hk0 := Found.Pnp1381.sk0_sound H w r low hi low0 hi0 k0 d0 fl0 a2.1 hfl0 hst0 hl0' hlo
  have hk1 := Found.Pnp1380.sk1_sound H w r low hi low1 hi1 k1 d1 fl1 a2.2 hfl1 hst1 hl1' hlo
  have hc4 := Found.Pnp1382.cnt_sound H w r low hi n1 n2 g g3 lb a1.2 hlb hlo
  exact Found.Pnp1379.load_winQ c (pw 2 low.length) (Found.Pnp1373.pw_pos _) H vals w r hc k0 n1 k1 n2 l0 l1 j0 j1
    hk0 hk1 hl0 hl1 hc4.1 hc4.2.1 hc4.2.2.1 hc4.2.2.2

end Found.Pnp1383

#print axioms Found.Pnp1383.fld_win
