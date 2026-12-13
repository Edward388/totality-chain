/-
  T330 piece 1405. found/Pnp1405 -- the count check by values (route (a)-2, step (viii), PNP_MAP note 91
  progress 79): cntZ is cntP (Pnp1392) with the value comparisons eqzB (Pnp1402) and pwzB (Pnp1403) in
  place of the list comparisons, so it accepts fields read in a fixed width. cntZ_sound: an accepted
  check with binV lb the window length and lo = low + 2^s hi gives the hypotheses hn, h1, h2, h3 of
  load_winQ (Pnp1379), through cnt_h1, cnt_h2, cnt_h3 (Pnp1375)).

  cntZ; cntZ_sound.
    * cntZ; cntZ_sound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1404

namespace Found.Pnp1405

open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp707 (segI)
open Found.Pnp740 (nthP)
open Found.Pnp1354 (allF)
open Found.Pnp1302 (addL binV_addL)
open Found.Pnp1380 (andT)
open Found.Pnp1402 (eqzB eqzB_sound)
open Found.Pnp1403 (pwzB pwz_sound)

def cntZ (low n1 n2 g g3 lb : List Bool) : Bool :=
  eqzB (addL false n1 n2) lb && pwzB low (addL false (addL false low n1) g) &&
    (allF n2 || allF g) && pwzB low (addL false n2 g3)

theorem cntZ_sound (H : Nat -> List (Prod Nat Nat)) (w r : Nat) (low hi n1 n2 g g3 lb : List Bool)
    (hok : cntZ low n1 n2 g g3 lb = true) (hlb : binV lb = (nthP (H w) r).2)
    (hlo : (nthP (H w) r).1 = binV low + pw 2 low.length * binV hi) :
    binV n1 + binV n2 = (nthP (H w) r).2 /\
    (nthP (H w) r).1 + binV n1 <= (segI (pw 2 low.length) (nthP (H w) r).1 + 1) * pw 2 low.length /\
    (0 < binV n2 -> (nthP (H w) r).1 + binV n1 = (segI (pw 2 low.length) (nthP (H w) r).1 + 1) * pw 2 low.length) /\
    binV n2 <= pw 2 low.length := by
  have a1 := andT _ _ hok
  have a2 := andT _ _ a1.1
  have a3 := andT _ _ a2.1
  have e1 := eqzB_sound _ _ a3.1
  have e2 := pwz_sound _ _ a3.2
  have e4 := pwz_sound _ _ a1.2
  rw [Found.Pnp1382.binV_pow] at e2 e4
  have v1 : binV n1 + binV n2 = binV lb := by
    rw [<- e1, binV_addL]; exact (Nat.add_zero _).symm
  have v2 : binV low + binV n1 + binV g = pw 2 low.length := by
    rw [<- e2, binV_addL, binV_addL]; rfl
  have v4 : binV n2 + binV g3 = pw 2 low.length := by
    rw [<- e4, binV_addL]; rfl
  have hg : 0 < binV n2 -> binV g = 0 := fun hp => by
    cases Found.Pnp1382.or_split _ _ a2.2 with
    | inl hz => rw [Found.Pnp1356.allF_val n2 hz] at hp; exact absurd hp (Nat.lt_irrefl 0)
    | inr hz => exact Found.Pnp1356.allF_val g hz
  refine ⟨v1.trans hlb, ?_, ?_, Found.Pnp1375.cnt_h3 _ _ _ v4⟩
  · rw [hlo]; exact Found.Pnp1375.cnt_h1 low hi (binV n1) (binV g) v2
  · rw [hlo]; exact Found.Pnp1375.cnt_h2 low hi (binV n1) (binV n2) (binV g) v2 hg

end Found.Pnp1405

#print axioms Found.Pnp1405.cntZ_sound
