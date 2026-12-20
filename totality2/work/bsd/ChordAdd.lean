/-
  bsd/ChordAdd.lean — BSD goal T39F-E1c-4 -4 (the chord branch of stmt/bsdf/Sha.AffAddK): for affine points
  P1 = (x1, y1), P2 = (x2, y2) of E over K = Q[t]/(g) (g an NF) with x1 different from x2, the value of the
  six-term tuple bsd/LawTup6 at (P1, P2) satisfies AffAddK: the first clause is empty (x1 differs from x2), the
  slope lam of the second clause exists (bsd/LamEx.lam_chord) and the value is proportional to the chord sum
  [x3 : y3 : 1] (bsd/Chord6.prop_chord).
    aff_chord   the statement
  Lean 4 core plus bsd/Chord6, bsd/LamEx. Proofs by hand.
-/
import bsd.Chord6
import bsd.LamEx

namespace ChordAdd
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

/-- **The chord branch of the affine addition relation.** -/
theorem aff_chord (hnf : NF g) (E : WCurve) (x1 y1 x2 y2 : Kt g)
    (h1 : evalK g (eqE E) [x1.1, y1.1, kone g] = []) (h2 : evalK g (eqE E) [x2.1, y2.1, kone g] = [])
    (hd : x1.1 ≠ x2.1) :
    AffAddK g E x1.1 y1.1 x2.1 y2.1 (valAt g [LawTup6.tupX3 E, LawTup6.tupY3 E, LawTup6.tupZ3 E]
      ([x1, y1, CRing.one KR, x2, y2, CRing.one KR].map Subtype.val)) := by
  unfold AffAddK
  intro c s
  refine ⟨fun h => (hd h.1).elim, fun _ => ?_⟩
  obtain ⟨lam, hlK, hlam⟩ := LamEx.lam_chord g n hg hg1 hnf x1 y1 x2 y2 hd
  refine ⟨lam, hlK, Or.inl ⟨hd, hlam⟩, ?_⟩
  exact Chord6.prop_chord g n hg hg1 hnf E x1 y1 x2 y2 ⟨lam, hlK⟩ h1 h2 hd (Subtype.ext hlam)

end

end ChordAdd

#print axioms ChordAdd.aff_chord
