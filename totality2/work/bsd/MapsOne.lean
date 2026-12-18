/-
  bsd/MapsOne.lean — BSD goal T39F-E1c-4 -13 (one law vanishes): for the cover cov E = [L9, L6]
  (bsd/MapsAtO.cov), if at a point xs one law value is zero (no nonzero entry) and the other is nonzero, the cover
  sends xs to the nonzero value. Used on the diagonal (the six-term law vanishes there, tangent branch) and,
  if the nine-term law vanishes at (P, -P), on the opposite-point branch.
    maps_9       L6 value zero, L9 value nonzero
    maps_6       L9 value zero, L6 value nonzero
  Lean 4 core plus bsd/MapsAtO, bsd/PtCases. Proofs by hand.
-/
import bsd.MapsAtO
import bsd.PtCases

namespace MapsOne
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

include hg hg1 in
/-- **The six-term value is zero and the nine-term value is nonzero.** -/
theorem maps_9 (E : WCurve) (xs : List QP)
    (h6 : ¬ NzK (valAt g [LawTup6.tupX3 E, LawTup6.tupY3 E, LawTup6.tupZ3 E] xs))
    (h9 : NzK (valAt g [LawTup9.tupX3 E, LawTup9.tupY3 E, LawTup9.tupZ3 E] xs)) :
    MapsTo g (MapsAtO.cov E) xs (valAt g [LawTup9.tupX3 E, LawTup9.tupY3 E, LawTup9.tupZ3 E] xs) := by
  refine ⟨h9, ⟨_, List.Mem.head _, h9⟩, ?_⟩
  intro tup htup hnz
  exact MapsAtO.mem2 (fun tup => NzK (valAt g tup xs) → PropK g (valAt g tup xs)
      (valAt g [LawTup9.tupX3 E, LawTup9.tupY3 E, LawTup9.tupZ3 E] xs)) _ _
    (fun _ => PtCases.prop_refl g n hg hg1 _) (fun h => absurd h h6) tup htup hnz

include hg hg1 in
/-- **The nine-term value is zero and the six-term value is nonzero.** -/
theorem maps_6 (E : WCurve) (xs : List QP)
    (h9 : ¬ NzK (valAt g [LawTup9.tupX3 E, LawTup9.tupY3 E, LawTup9.tupZ3 E] xs))
    (h6 : NzK (valAt g [LawTup6.tupX3 E, LawTup6.tupY3 E, LawTup6.tupZ3 E] xs)) :
    MapsTo g (MapsAtO.cov E) xs (valAt g [LawTup6.tupX3 E, LawTup6.tupY3 E, LawTup6.tupZ3 E] xs) := by
  refine ⟨h6, ⟨_, List.Mem.tail _ (List.Mem.head _), h6⟩, ?_⟩
  intro tup htup hnz
  exact MapsAtO.mem2 (fun tup => NzK (valAt g tup xs) → PropK g (valAt g tup xs)
      (valAt g [LawTup6.tupX3 E, LawTup6.tupY3 E, LawTup6.tupZ3 E] xs)) _ _
    (fun h => absurd h h9) (fun _ => PtCases.prop_refl g n hg hg1 _) tup htup hnz

end

end MapsOne

#print axioms MapsOne.maps_9
#print axioms MapsOne.maps_6
