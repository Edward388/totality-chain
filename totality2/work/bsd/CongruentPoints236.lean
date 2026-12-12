/-
  bsd/CongruentPoints236.lean — T39 goal G306: points for congruent curves in 46001–46200 with Tunnell A = 2B
  (n = 46001, 46002, 46007, 46018, 46029, 46039, 46046, 46065, 46081, 46095, 46110, 46138, 46145, 46169, 46189, 46190, 46191), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints236
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (46001, true, 16761564739921, 19040, 6910646431494906969),
   (46002, false, 17424, 5, 151789176),
   (46007, true, 514609225, 102, 4286822538115),
   (46018, true, 3980557, 1, 7941211215),
   (46029, true, 2275923, 1, 3432792168),
   (46039, true, 102487, 1, 29312976),
   (46046, true, 66654, 1, 12442080),
   (46065, true, 2512225, 3, 3927281300),
   (46081, true, 909476932225, 3926, 541717907597569305),
   (46095, false, 37548420, 127, 4549906875150),
   (46110, true, 488766, 1, 340181136),
   (46138, true, 53100, 1, 6056940),
   (46145, true, 38715655, 27, 119244217400),
   (46169, true, 2279817, 7, 426131376),
   (46189, false, 13340197, 17, 1731828852),
   (46190, false, 20997199, 56, 656739751401),
   (46191, true, 748225, 3, 538123420)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 17 := rfl

end CongruentPoints236

#print axioms CongruentPoints236.on_curve
#print axioms CongruentPoints236.indep
#print axioms CongruentPoints236.count
