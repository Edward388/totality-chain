/-
  bsd/CongruentPoints531.lean — T39 goal G779: points for congruent curves in 105001–105200 with Tunnell A = 2B
  (n = 105006, 105038, 105041, 105079, 105090, 105094, 105110, 105171), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints531
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (105006, false, 61347, 1, 21108087),
   (105038, true, 190223818, 33, 2096266474360),
   (105041, false, 19343, 1, 14359176),
   (105079, true, 3171961, 3, 5392333700),
   (105090, true, 230640, 1, 98598600),
   (105094, false, 1468898, 9, 10162367704),
   (105110, true, 132940, 1, 29676900),
   (105171, false, 144976128, 43, 1560504573936)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints531

#print axioms CongruentPoints531.on_curve
#print axioms CongruentPoints531.indep
#print axioms CongruentPoints531.count
