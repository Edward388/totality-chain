/-
  bsd/CongruentPoints725.lean — T39 goal G843: points for congruent curves in 143801–144000 with Tunnell A = 2B
  (n = 143871, 143891, 143895, 143903, 143927, 143934, 143951, 143970, 143995), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints725
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (143871, true, 15702337, 8, 50401758239),
   (143891, false, 676783, 8, 7555484889),
   (143895, true, 39920775887521, 14665, 159339930836270781556),
   (143903, false, 1459264, 5, 3972299016),
   (143927, false, 9209263, 16, 108264681945),
   (143934, true, 236992, 1, 91656656),
   (143951, true, 894025089841, 1153, 825733500863303760),
   (143970, true, 144150, 1, 2734200),
   (143995, true, 1166445, 1, 1250148900)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints725

#print axioms CongruentPoints725.on_curve
#print axioms CongruentPoints725.indep
#print axioms CongruentPoints725.count
