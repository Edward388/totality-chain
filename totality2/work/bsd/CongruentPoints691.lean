/-
  bsd/CongruentPoints691.lean — T39 goal G840: points for congruent curves in 137001–137200 with Tunnell A = 2B
  (n = 137046, 137057, 137067, 137069, 137071, 137085, 137111, 137126, 137149, 137170, 137189, 137190), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints691
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (137046, true, 2370277, 3, 3116214829),
   (137057, true, 9499426225, 237, 542438342908460),
   (137067, true, 141267, 1, 12850740),
   (137069, false, 21284228, 13, 42178228806),
   (137071, true, 15742873417441, 7085, 56181645738775688364),
   (137085, false, 1299600, 13, 26369208900),
   (137111, true, 2235964, 1, 3337176270),
   (137126, true, 18580573, 3, 79915044473),
   (137149, false, 56347, 1, 29681268),
   (137170, true, 37749184, 3, 231808301648),
   (137189, true, 701056788285529, 49970, 16195312870784107965333),
   (137190, false, 16165419, 13, 66823276779)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints691

#print axioms CongruentPoints691.on_curve
#print axioms CongruentPoints691.indep
#print axioms CongruentPoints691.count
