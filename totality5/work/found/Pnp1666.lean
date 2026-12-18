/-
  T330 piece 1666. found/Pnp1666 -- soundness of the second skip check for a source two segments below
  (route (a)-2, PNP_MAP note 91 progress 315): an accepted skA (Pnp1665), with the flag on meaning
  that the source segment starts at the segment of lo2 = low2 + 2^s hi2, gives the skip hypothesis
  hk1 of load_winQ (Pnp1379): the skip field is 2^(s+1) = (segI lo + 1) 2^s - srcK 1 since the high
  chunk of lo is hi2 + 1 (skA_sound). The arithmetic is two_seg.

  two_seg, skA_sound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1665
import found.Pnp1380
import found.Pnp1373
import found.Pnp1320
import found.Pnp1316
import found.Pnp1382

namespace Found.Pnp1666

set_option autoImplicit false

open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp707 (segI)
open Found.Pnp740 (nthP)
open Found.Pnp1320 (srcV srcK)
open Found.Pnp1665 (skA)

theorem two_seg (a P : Nat) : (a + 1 + 1) * P - a * P = 2 * P := by
  have e : (a + 1 + 1) * P = a * P + 2 * P := by lib_nat
  rw [e]; exact Found.Pnp1316.add_sub_l _ _

theorem skA_sound (H : Nat -> List (Prod Nat Nat)) (w r : Nat) (low hi low2 hi2 kb rf : List Bool) (fl : Bool)
    (hok : skA (fl :: rf) hi hi2 low kb = true)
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
    have hb := Found.Pnp1380.andT _ _ hok
    have hi1 := (Found.Pnp1371.incB_sound hi2 hi hb.1).1
    have hk : binV kb = pw 2 (low.length + 1) :=
      (Found.Pnp1403.pwz_sound (false :: low) kb hb.2).trans (Found.Pnp1382.binV_pow _)
    have s2 := Found.Pnp1373.seg_low low2 hi2
    rw [hl] at s2
    rw [hk, hst rfl, hlo, Found.Pnp1373.seg_low low hi, s2, hi1, two_seg]
    rfl

end Found.Pnp1666

#print axioms Found.Pnp1666.two_seg
#print axioms Found.Pnp1666.skA_sound
