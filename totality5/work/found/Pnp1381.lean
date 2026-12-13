/-
  T330 piece 1381. found/Pnp1381 -- the first skip check (route (a)-2, step (viii), PNP_MAP note 91
  progress 70): skOk0 fl hi' hi kb low d accepts when the claim flag fl is off, and otherwise checks
  that the high bits hi of lo are those hi' of the source start plus d (selB) and that the skip field
  kb is the low bits of lo followed by d (eqB). sk0_sound: with the flag off meaning no source and the
  flag on meaning the source segment starts at the segment of lo' = low' + 2^s hi', an accepted check
  gives the hypothesis hk0 of load_winQ (Pnp1379), through skip_sub (Pnp1373)).

  skOk0; sk0_sound.
    * skOk0; sk0_sound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1380

namespace Found.Pnp1381

open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp707 (segI)
open Found.Pnp740 (nthP)
open Found.Pnp1320 (srcV srcK)
open Found.Pnp1353 (eqB eqB_sound)
open Found.Pnp1372 (selB selB_sound)

def skOk0 : Bool -> List Bool -> List Bool -> List Bool -> List Bool -> Bool -> Bool
  | false, _, _, _, _, _ => true
  | true, hi', hi, kb, low, d => selB d hi' hi && eqB kb (low ++ [d])

/-- An accepted first skip check gives the skip hypothesis of load_winQ. -/
theorem sk0_sound (H : Nat -> List (Prod Nat Nat)) (w r : Nat) (low hi low' hi' kb : List Bool) (d fl : Bool)
    (hok : skOk0 fl hi' hi kb low d = true)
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
    have hb := Found.Pnp1380.andT _ _ hok
    have hs := (selB_sound _ _ _ hb.1).1
    rw [eqB_sound _ _ hb.2, hst rfl, hlo]
    exact Found.Pnp1373.skip_sub low hi low' hi' d hs hl

end Found.Pnp1381

#print axioms Found.Pnp1381.sk0_sound
