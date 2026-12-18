/-
  T330 piece 1410. found/Pnp1410 -- soundness of the window check by values (route (a)-2, step (viii),
  PNP_MAP note 91 progress 79): skZ0_sound / skZ1_sound give the skip hypotheses hk0 / hk1 of load_winQ
  (Pnp1379) from the Booleans skZ0 (Pnp1408) and skZ1 (Pnp1409), through the value lemmas sufz_sound /
  zsz_sound (Pnp1403) and skip_sub / skip1_sub (Pnp1373, Pnp1374). winZ joins skZ0, skZ1 and cntZ
  (Pnp1405), the second skip check passing in three ways (PNP_MAP note 91 progress 311-316): a zero
  second count n2 (that list is not read; load_win0, Pnp1664), skZ1 (source one segment below or at the
  next segment) or skA (source two segments below; skA_sound, Pnp1666); fldZ_win: an accepted window check by values, with the claim flags meaning no source or a
  source segment starting at the segment of the given source starts, the length field the window
  length and lo = low + 2^s hi, makes the loaded window the register of the window configuration).

  winZ; skZ0_sound, skZ1_sound, fldZ_win.
    * winZ; skZ0_sound, skZ1_sound, fldZ_win.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1409
import found.Pnp1664
import found.Pnp1666

namespace Found.Pnp1410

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
open Found.Pnp1380 (andT)
open Found.Pnp1372 (selB_sound)
open Found.Pnp1405 (cntZ)
open Found.Pnp1408 (skZ0)
open Found.Pnp1409 (skZ1)

theorem skZ0_sound (H : Nat -> List (Prod Nat Nat)) (w r : Nat) (low hi low' hi' kb rf rd : List Bool) (d fl : Bool)
    (hok : skZ0 (fl :: rf) (d :: rd) hi' hi low kb = true)
    (hfl : fl = false -> srcV (pw 2 low.length) H w r 0 = none)
    (hst : fl = true -> srcK (pw 2 low.length) H w r 0 =
      segI (pw 2 low.length) (binV low' + pw 2 low.length * binV hi') * pw 2 low.length)
    (hl : low'.length = low.length) (hlo : (nthP (H w) r).1 = binV low + pw 2 low.length * binV hi) :
    srcV (pw 2 low.length) H w r 0 = none \/
      binV kb = (nthP (H w) r).1 - srcK (pw 2 low.length) H w r 0 := by
  cases fl with
  | false => exact Or.inl (hfl rfl)
  | true =>
    right
    have hb := andT _ _ hok
    have hs := (selB_sound _ _ _ hb.1).1
    rw [Found.Pnp1403.sufz_sound d rd low kb hb.2, hst rfl, hlo]
    exact Found.Pnp1373.skip_sub low hi low' hi' d hs hl

theorem skZ1_sound (H : Nat -> List (Prod Nat Nat)) (w r : Nat) (low hi low2 hi2 kb rf rd : List Bool) (d fl : Bool)
    (hok : skZ1 (fl :: rf) (d :: rd) hi hi2 low kb = true)
    (hfl : fl = false -> srcV (pw 2 low.length) H w r 1 = none)
    (hst : fl = true -> srcK (pw 2 low.length) H w r 1 =
      segI (pw 2 low.length) (binV low2 + pw 2 low.length * binV hi2) * pw 2 low.length)
    (hl : low2.length = low.length) (hlo : (nthP (H w) r).1 = binV low + pw 2 low.length * binV hi) :
    srcV (pw 2 low.length) H w r 1 = none \/
      binV kb = (segI (pw 2 low.length) (nthP (H w) r).1 + 1) * pw 2 low.length - srcK (pw 2 low.length) H w r 1 := by
  cases fl with
  | false => exact Or.inl (hfl rfl)
  | true =>
    right
    have hb := andT _ _ hok
    have hs := (selB_sound _ _ _ hb.1).1
    rw [Found.Pnp1403.zsz_sound d rd low kb hb.2, hst rfl, hlo]
    exact Found.Pnp1374.skip1_sub low hi low2 hi2 d hs hl

def winZ (F0 D0 F1 D1 low hi hi0 hi1 k0 k1 n1 n2 g g3 lb : List Bool) : Bool :=
  skZ0 F0 D0 hi0 hi low k0 && (Found.Pnp1354.allF n2 || skZ1 F1 D1 hi hi1 low k1 || Found.Pnp1665.skA F1 hi hi1 low k1) &&
    cntZ low n1 n2 g g3 lb

/-- An accepted window check by values loads the register of the window configuration. -/
theorem fldZ_win (c : Cfg) (H : Nat -> List (Prod Nat Nat)) (vals : List Val) (w r : Nat) (hc : c.regs r = [])
    (f0 d0 f1 d1 : Bool) (r0 q0 r1 q1 low hi low0 hi0 low1 hi1 k0 k1 n1 n2 g g3 lb : List Bool)
    (l0 l1 : List (Option Bool)) (j0 j1 : Nat)
    (hok : winZ (f0 :: r0) (d0 :: q0) (f1 :: r1) (d1 :: q1) low hi hi0 hi1 k0 k1 n1 n2 g g3 lb = true)
    (hfl0 : f0 = false -> srcV (pw 2 low.length) H w r 0 = none)
    (hfl1 : f1 = false -> srcV (pw 2 low.length) H w r 1 = none)
    (hst0 : f0 = true -> srcK (pw 2 low.length) H w r 0 =
      segI (pw 2 low.length) (binV low0 + pw 2 low.length * binV hi0) * pw 2 low.length)
    (hst1 : f1 = true -> srcK (pw 2 low.length) H w r 1 =
      segI (pw 2 low.length) (binV low1 + pw 2 low.length * binV hi1) * pw 2 low.length)
    (hl0' : low0.length = low.length) (hl1' : low1.length = low.length)
    (hlb : binV lb = (nthP (H w) r).2) (hlo : (nthP (H w) r).1 = binV low + pw 2 low.length * binV hi)
    (hl0 : l0 = appO (srcL (pw 2 low.length) H vals w r 0) (nN j0))
    (hl1 : l1 = appO (srcL (pw 2 low.length) H vals w r 1) (nN j1)) :
    rA (decL (binV n2) (dropC (binV k1) l1)) (rA (decL (binV n1) (dropC (binV k0) l0)) []) =
      (Found.Pnp746.winCfg c (pw 2 low.length) H vals w).regs r := by
  have a1 := andT _ _ hok
  have a2 := andT _ _ a1.1
  have hk0 := skZ0_sound H w r low hi low0 hi0 k0 r0 q0 d0 f0 a2.1 hfl0 hst0 hl0' hlo
  have hc4 := Found.Pnp1405.cntZ_sound H w r low hi n1 n2 g g3 lb a1.2 hlb hlo
  cases hz : Found.Pnp1354.allF n2 with
  | true =>
    exact Found.Pnp1664.load_win0 c (pw 2 low.length) (Found.Pnp1373.pw_pos _) H vals w r hc k0 n1 k1 n2 l0 l1 j0 j1
      hk0 hl0 hl1 (Found.Pnp1356.allF_val n2 hz) hc4.1 hc4.2.1 hc4.2.2.2
  | false =>
    have hk1 : srcV (pw 2 low.length) H w r 1 = none \/
        binV k1 = (segI (pw 2 low.length) (nthP (H w) r).1 + 1) * pw 2 low.length - srcK (pw 2 low.length) H w r 1 := by
      cases hs : skZ1 (f1 :: r1) (d1 :: q1) hi hi1 low k1 with
      | true => exact skZ1_sound H w r low hi low1 hi1 k1 r1 q1 d1 f1 hs hfl1 hst1 hl1' hlo
      | false =>
        have t := a2.2
        rw [hz, hs] at t
        exact Found.Pnp1666.skA_sound H w r low hi low1 hi1 k1 r1 f1 t hfl1 hst1 hl1' hlo
    exact Found.Pnp1379.load_winQ c (pw 2 low.length) (Found.Pnp1373.pw_pos _) H vals w r hc k0 n1 k1 n2 l0 l1 j0 j1
      hk0 hk1 hl0 hl1 hc4.1 hc4.2.1 hc4.2.2.1 hc4.2.2.2

end Found.Pnp1410

#print axioms Found.Pnp1410.skZ0_sound
#print axioms Found.Pnp1410.skZ1_sound
#print axioms Found.Pnp1410.fldZ_win
