/-
  bsd/MapsUniq2.lean — BSD goal T39F-E1c-4 (the image of a cover is unique, canonical arguments): for canonical xs,
  w₁, w₂, two MapsTo images of xs are proportional (bsd/MapsUniq.maps_uniq with hval from bsd/ValK.valAt_K).
    maps_uniq2  the statement
  Lean 4 core plus bsd/MapsUniq, bsd/ValK. Proofs by hand.
-/
import bsd.MapsUniq
import bsd.ValK

namespace MapsUniq2
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing

/-- **Two images of one canonical point under a cover are proportional.** -/
theorem maps_uniq2 (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ) (hnf : NF g)
    (cover : List (List IPoly)) (xs w1 w2 : List QP) (hx : ∀ a, a ∈ xs → KElt g a)
    (hw1 : ∀ a, a ∈ w1 → KElt g a) (hw2 : ∀ a, a ∈ w2 → KElt g a)
    (h1 : MapsTo g cover xs w1) (h2 : MapsTo g cover xs w2) : PropK g w1 w2 :=
  MapsUniq.maps_uniq g n hg hg1 hnf cover xs w1 w2 hw1 hw2
    (fun tup _ => ValK.valAt_K g n hg hg1 xs hx tup) h1 h2

end MapsUniq2

#print axioms MapsUniq2.maps_uniq2
