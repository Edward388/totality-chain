/-
  bsd/AffBr.lean — BSD goal T39F-E1c-4 -6 (the affine, affine branch of the addition relation): for two affine
  points of E over K = Q[t]/(g) some value R satisfies AffAddK. The three cases are decided by looking at
  canonical representatives (lists), with no decidable equality on Q:
    x1 differs from x2           the six-term chord law (bsd/ChordAdd.aff_chord)
    x1 = x2 and s = 0            the six-term law, proportional to O (bsd/SOpp.aff_O)
    x1 = x2 and s not zero       the nine-term tangent law (bsd/TanAdd.aff_tan)
  where s = y1 + y2 + a1 x2 + a3.
    nil_cases    a list is empty or not
    aff_O_add    the second case gives AffAddK
    aff_br       the statement
  Lean 4 core plus bsd/ChordAdd, bsd/SOpp, bsd/TanAdd, bsd/AffSplit. Proofs by hand.
-/
import bsd.ChordAdd
import bsd.SOpp
import bsd.TanAdd
import bsd.AffSplit

namespace AffBr
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval

/-- A list is empty or not. -/
theorem nil_cases {α : Type} : ∀ l : List α, l = [] ∨ ¬ l = []
  | [] => Or.inl rfl
  | _ :: _ => Or.inr (fun h => nomatch h)

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

/-- **The case x1 = x2, s = 0 gives AffAddK** (the second clause has a false premise). -/
theorem aff_O_add (E : WCurve) (x1 y1 x2 y2 : Kt g) (h1 : evalK g (eqE E) [x1.1, y1.1, kone g] = [])
    (hx : x1.1 = x2.1)
    (hs : kadd g (kadd g (kadd g y1.1 y2.1) (kmul g (kofInt g E.a1) x2.1)) (kofInt g E.a3) = []) :
    AffAddK g E x1.1 y1.1 x2.1 y2.1 (valAt g [LawTup6.tupX3 E, LawTup6.tupY3 E, LawTup6.tupZ3 E]
      ([x1, y1, CRing.one KR, x2, y2, CRing.one KR].map Subtype.val)) :=
  ⟨fun _ => SOpp.aff_O g n hg hg1 E x1 y1 x2 y2 h1 hx hs, fun hn => absurd ⟨hx, hs⟩ hn⟩

include hg hg1 in
/-- **The affine, affine branch: some value satisfies AffAddK.** -/
theorem aff_br (hnf : NF g) (E : WCurve) (x1 y1 x2 y2 : Kt g)
    (h1 : evalK g (eqE E) [x1.1, y1.1, kone g] = []) (h2 : evalK g (eqE E) [x2.1, y2.1, kone g] = []) :
    ∃ R : List QP, AffAddK g E x1.1 y1.1 x2.1 y2.1 R := by
  cases AffSplit.x_cases g n hg hg1 x1 x2 with
  | inr hd => exact ⟨_, ChordAdd.aff_chord g n hg hg1 hnf E x1 y1 x2 y2 h1 h2 hd⟩
  | inl he =>
    have hx : x1.1 = x2.1 := congrArg Subtype.val he
    cases nil_cases (kadd g (kadd g (kadd g y1.1 y2.1) (kmul g (kofInt g E.a1) x2.1)) (kofInt g E.a3)) with
    | inl hs => exact ⟨_, aff_O_add g n hg hg1 E x1 y1 x2 y2 h1 hx hs⟩
    | inr hsn => exact ⟨_, TanAdd.aff_tan g n hg hg1 hnf E x1 y1 x2 y2 h1 h2 hx hsn⟩

end

end AffBr

#print axioms AffBr.nil_cases
#print axioms AffBr.aff_O_add
#print axioms AffBr.aff_br
