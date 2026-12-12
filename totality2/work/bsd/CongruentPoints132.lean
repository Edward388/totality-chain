/-
  bsd/CongruentPoints132.lean — T39 goal G192: points for congruent curves in 25201–25400 with Tunnell A = 2B
  (n = 25206, 25207, 25214, 25221, 25231, 25233, 25234, 25258, 25259, 25267, 25279, 25285, 25311, 25313, 25322, 25345, 25365, 25379, 25385), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints132
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (25206, false, 11094, 1, 2383920),
   (25207, true, 15194260225, 342, 1837322622602585),
   (25214, false, 522242, 9, 1426850992),
   (25221, false, 22743, 2, 14822451),
   (25231, true, 27678407, 19, 137506325976),
   (25233, false, 1365952223, 812, 612815874549425),
   (25234, true, 42284, 1, 6976860),
   (25258, true, 69966193, 48, 324894342025),
   (25259, true, 525625, 2, 373971675),
   (25267, true, 18694798931655625, 471844, 2437653945485174109879675),
   (25279, true, 34423793, 16, 198369514167),
   (25285, true, 3161250625, 316, 106954563158625),
   (25311, true, 16426839, 25, 17938108188),
   (25313, false, 225, 1, 379680),
   (25322, true, 27500, 1, 1778700),
   (25345, true, 469225, 1, 320949900),
   (25365, false, 319264004, 119, 2940930377594),
   (25379, true, 2951205625, 332, 51085964064525),
   (25385, true, 7322657893681, 16849, 3515175674476266996)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 19 := rfl

end CongruentPoints132

#print axioms CongruentPoints132.on_curve
#print axioms CongruentPoints132.indep
#print axioms CongruentPoints132.count
