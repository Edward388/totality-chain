/-
  bsd/CongruentPoints292.lean — T39 goal G365: points for congruent curves in 57201–57400 with Tunnell A = 2B
  (n = 57211, 57226, 57237, 57239, 57246, 57270, 57305, 57310, 57327, 57343, 57365, 57387), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints292
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (57211, true, 444411, 1, 293797680),
   (57226, false, 179114, 17, 6998911920),
   (57237, true, 57963, 1, 2201760),
   (57239, true, 1221025, 2, 1325300535),
   (57246, false, 974400, 113, 721556403120),
   (57270, true, 101430, 1, 26661600),
   (57305, true, 900601, 1, 852938424),
   (57310, true, 271441, 2, 75732039),
   (57327, true, 3764473, 1, 7303077620),
   (57343, false, 27225, 1, 8327220),
   (57365, true, 11015235, 13, 17356554600),
   (57387, true, 108288, 1, 30219120)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints292

#print axioms CongruentPoints292.on_curve
#print axioms CongruentPoints292.indep
#print axioms CongruentPoints292.count
