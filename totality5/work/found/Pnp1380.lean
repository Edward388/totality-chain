/-
  T330 piece 1380. found/Pnp1380 -- the second skip check (route (a)-2, step (viii), PNP_MAP note 91
  progress 70): skOk1 fl hi hi2 kb d accepts when the claim flag fl is off, and otherwise checks that
  the high bits hi2 of the source start are those of lo plus the negation of d (selB) and that the
  skip field kb is zero bits followed by d (eqB). sk1_sound: with the flag off meaning no source and
  the flag on meaning the source segment starts at the segment of lo2 = low2 + 2^s hi2, an accepted
  check gives the hypothesis hk1 of load_winQ (Pnp1379), through skip1_sub (Pnp1374)).

  skOk1; sk1_sound.
    * skOk1; sk1_sound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1379
import found.Pnp1352
import found.Pnp1374

namespace Found.Pnp1380

open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp707 (segI)
open Found.Pnp743 (Val)
open Found.Pnp740 (nthP)
open Found.Pnp1320 (srcV srcK)
open Found.Pnp1352 (zB)
open Found.Pnp1353 (eqB eqB_sound)
open Found.Pnp1372 (selB selB_sound)

def skOk1 : Bool -> List Bool -> List Bool -> List Bool -> Bool -> Nat -> Bool
  | false, _, _, _, _, _ => true
  | true, hi, hi2, kb, d, s => selB (!d) hi hi2 && eqB kb (zB s ++ [d])

theorem andT : forall (a b : Bool), (a && b) = true -> a = true /\ b = true
  | true, true, _ => ⟨rfl, rfl⟩
  | true, false, h => nomatch h
  | false, _, h => nomatch h

/-- An accepted second skip check gives the skip hypothesis of load_winQ. -/
theorem sk1_sound (H : Nat -> List (Prod Nat Nat)) (w r : Nat) (low hi low2 hi2 kb : List Bool) (d fl : Bool)
    (hok : skOk1 fl hi hi2 kb d low.length = true)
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
    rw [eqB_sound _ _ hb.2, hst rfl, hlo]
    exact Found.Pnp1374.skip1_sub low hi low2 hi2 d hs hl

end Found.Pnp1380

#print axioms Found.Pnp1380.andT
#print axioms Found.Pnp1380.sk1_sound
