/-
  bsd/CongruentPoints176.lean — T39 goal G239: points for congruent curves in 34001–34200 with Tunnell A = 2B
  (n = 34013, 34026, 34030, 34041, 34045, 34071, 34086, 34099, 34111, 34185, 34190), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints176
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (34013, false, 24367, 4, 84865305),
   (34026, true, 62163117, 37, 324545368401),
   (34030, true, 218489, 2, 79886163),
   (34041, false, 5103, 2, 9720081),
   (34045, true, 1918225, 2, 2650038225),
   (34071, true, 118168875049, 1862, 1098538712131085),
   (34086, true, 8688576, 5, 25487311824),
   (34099, true, 48373, 1, 7546188),
   (34111, false, 11272527, 184, 3877216476777),
   (34185, true, 42135, 1, 5056200),
   (34190, true, 3856098636, 187, 227653686134316)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints176

#print axioms CongruentPoints176.on_curve
#print axioms CongruentPoints176.indep
#print axioms CongruentPoints176.count
