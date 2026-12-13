/-
  T330 piece 1392. found/Pnp1392 -- the count check in the tape form (route (a)-2, step (viii), PNP_MAP
  note 91 progress 76): pwB low m (Pnp1391) is the comparison eqB m (zB |low| ++ [true]) used in cntOk
  (pwB_eqB), so cntP, which compares the two sums with 2^s by pwB as the tape does (PowAt), is cntOk
  at s = |low| (cntP_eq) and cnt_sound (Pnp1382) applies to it (cntP_sound)).

  cntP; pwB_eqB, cntP_eq, cntP_sound.
    * cntP; cntP_eq, cntP_sound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1391

namespace Found.Pnp1392

open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp707 (segI)
open Found.Pnp740 (nthP)
open Found.Pnp1352 (zB)
open Found.Pnp1353 (eqB)
open Found.Pnp1354 (allF)
open Found.Pnp1302 (addL)
open Found.Pnp1382 (cntOk)
open Found.Pnp1391 (pwB)

def cntP (low n1 n2 g g3 lb : List Bool) : Bool :=
  eqB (addL false n1 n2) lb && pwB low (addL false (addL false low n1) g) &&
    (allF n2 || allF g) && pwB low (addL false n2 g3)

theorem pwB_eqB : forall (l m : List Bool), pwB l m = eqB m (zB l.length ++ [true])
  | [], [] => rfl
  | [], false :: _ => rfl
  | [], true :: [] => rfl
  | [], true :: _ :: _ => rfl
  | _ :: _, [] => rfl
  | _ :: _, true :: _ => rfl
  | _ :: l, false :: m => pwB_eqB l m

theorem cntP_eq (low n1 n2 g g3 lb : List Bool) : cntP low n1 n2 g g3 lb = cntOk low n1 n2 g g3 lb low.length := by
  show (eqB (addL false n1 n2) lb && pwB low (addL false (addL false low n1) g) &&
    (allF n2 || allF g) && pwB low (addL false n2 g3)) = (eqB (addL false n1 n2) lb &&
    eqB (addL false (addL false low n1) g) (zB low.length ++ [true]) &&
    (allF n2 || allF g) && eqB (addL false n2 g3) (zB low.length ++ [true]))
  rw [pwB_eqB, pwB_eqB]

theorem cntP_sound (H : Nat -> List (Prod Nat Nat)) (w r : Nat) (low hi n1 n2 g g3 lb : List Bool)
    (hok : cntP low n1 n2 g g3 lb = true) (hlb : binV lb = (nthP (H w) r).2)
    (hlo : (nthP (H w) r).1 = binV low + pw 2 low.length * binV hi) :
    binV n1 + binV n2 = (nthP (H w) r).2 /\
    (nthP (H w) r).1 + binV n1 <= (segI (pw 2 low.length) (nthP (H w) r).1 + 1) * pw 2 low.length /\
    (0 < binV n2 -> (nthP (H w) r).1 + binV n1 = (segI (pw 2 low.length) (nthP (H w) r).1 + 1) * pw 2 low.length) /\
    binV n2 <= pw 2 low.length := by
  rw [cntP_eq] at hok
  exact Found.Pnp1382.cnt_sound H w r low hi n1 n2 g g3 lb hok hlb hlo

end Found.Pnp1392

#print axioms Found.Pnp1392.pwB_eqB
#print axioms Found.Pnp1392.cntP_eq
#print axioms Found.Pnp1392.cntP_sound
