/-
  bsd/MapsPt.lean — BSD goal T39F-E1c-4 -20 (the cover is a map E x E -> E): over K = Q[t]/(g), g irreducible, for a
  curve E with nonzero discriminant and any two points P, Q of E(K) given by any representatives, the cover
  cov E = [L9, L6] sends (P, Q) to a point of E(K): bsd/MapsExP.maps_exP with its affine-pair hypothesis supplied by
  bsd/MapsPairP.maps_pairP.
    maps_pt      the statement
  Lean 4 core plus bsd/MapsExP, bsd/MapsPairP. Proofs by hand.
-/
import bsd.MapsExP
import bsd.MapsPairP

namespace MapsPt
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

include hg hg1 in
/-- **The cover sends every pair of points of E(K) to a point of E(K).** -/
theorem maps_pt (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (hd : disc E ≠ 0) (X1 Y1 Z1 X2 Y2 Z2 : QP)
    (hP : PtE g E [X1, Y1, Z1]) (hQ : PtE g E [X2, Y2, Z2]) :
    ∃ w, PtE g E w ∧ MapsTo g (MapsAtO.cov E) ([X1, Y1, Z1] ++ [X2, Y2, Z2]) w :=
  MapsExP.maps_exP g n hg hg1 hnf hone E X1 Y1 Z1 X2 Y2 Z2 hP hQ
    (fun x1 y1 x2 y2 h1 h2 => MapsPairP.maps_pairP g n hg hg1 hnf hone E hd x1 y1 x2 y2 h1 h2)

end

end MapsPt

#print axioms MapsPt.maps_pt
