/-
  bsd/MapsChord.lean — BSD goal T39F-E1c-4 -11 (the cover at two affine points with different x): over
  K = Q[t]/(g), g irreducible, for two affine points of E with x1 different from x2, the nine-term law value also
  satisfies the affine addition relation (bsd/PropK9.chord_prop), so it is proportional to the six-term value
  (bsd/AffUniq.aff_uniq), which is nonzero (bsd/Z3Aff6.nz_aff_aff): the cover cov E sends [x1, y1, 1, x2, y2, 1]
  to the six-term value.
    aff_chord9   the nine-term value satisfies AffAddK when x1 differs from x2
    maps_chord   the statement
  Lean 4 core plus bsd/AffRel, bsd/PropK9, bsd/MapsAtO, bsd/PtCases. Proofs by hand.
-/
import bsd.AffRel
import bsd.PropK9
import bsd.MapsAtO
import bsd.PtCases

namespace MapsChord
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

/-- **The nine-term value satisfies AffAddK when x1 differs from x2.** -/
theorem aff_chord9 (hnf : NF g) (E : WCurve) (x1 y1 x2 y2 : Kt g)
    (h1 : evalK g (eqE E) [x1.1, y1.1, kone g] = []) (h2 : evalK g (eqE E) [x2.1, y2.1, kone g] = [])
    (hd : x1.1 ≠ x2.1) :
    AffAddK g E x1.1 y1.1 x2.1 y2.1 (valAt g [LawTup9.tupX3 E, LawTup9.tupY3 E, LawTup9.tupZ3 E]
      ([x1, y1, CRing.one KR, x2, y2, CRing.one KR].map Subtype.val)) := by
  obtain ⟨lam, hl, he, hp⟩ := PropK9.chord_prop g n hg hg1 hnf E x1 y1 x2 y2
    (Z3Aff6.on_curve g n hg hg1 E x1 y1 h1) (Z3Aff6.on_curve g n hg hg1 E x2 y2 h2) hd
  exact ⟨fun h => absurd h.1 hd, fun _ => ⟨lam, hl, Or.inl ⟨hd, he⟩, hp⟩⟩

/-- **The cover sends two affine points with different x to the six-term value.** -/
theorem maps_chord (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (x1 y1 x2 y2 : Kt g)
    (h1 : evalK g (eqE E) [x1.1, y1.1, kone g] = []) (h2 : evalK g (eqE E) [x2.1, y2.1, kone g] = [])
    (hd : x1.1 ≠ x2.1) :
    MapsTo g (MapsAtO.cov E) ([x1, y1, CRing.one KR, x2, y2, CRing.one KR].map Subtype.val)
      (valAt g [LawTup6.tupX3 E, LawTup6.tupY3 E, LawTup6.tupZ3 E]
        ([x1, y1, CRing.one KR, x2, y2, CRing.one KR].map Subtype.val)) := by
  have hx := AffRel.xs_elt g [x1, y1, CRing.one KR, x2, y2, CRing.one KR]
  have nz := Z3Aff6.nz_aff_aff g n hg hg1 hnf E x1 y1 x2 y2 h1 h2 hd
  refine ⟨nz, ⟨_, List.Mem.tail _ (List.Mem.head _), nz⟩, ?_⟩
  intro tup htup _
  exact MapsAtO.mem2 (fun tup => PropK g (valAt g tup ([x1, y1, CRing.one KR, x2, y2, CRing.one KR].map Subtype.val))
      (valAt g [LawTup6.tupX3 E, LawTup6.tupY3 E, LawTup6.tupZ3 E]
        ([x1, y1, CRing.one KR, x2, y2, CRing.one KR].map Subtype.val))) _ _
    (AffUniq.aff_uniq g n hg hg1 hnf hone E x1 y1 x2 y2 h1 h2 _ _
      (AffRel.val_elt g n hg hg1 _ _ hx) (AffRel.val_elt g n hg hg1 _ _ hx)
      (aff_chord9 g n hg hg1 hnf E x1 y1 x2 y2 h1 h2 hd) (ChordAdd.aff_chord g n hg hg1 hnf E x1 y1 x2 y2 h1 h2 hd))
    (PtCases.prop_refl g n hg hg1 _) tup htup

end

end MapsChord

#print axioms MapsChord.aff_chord9
#print axioms MapsChord.maps_chord
