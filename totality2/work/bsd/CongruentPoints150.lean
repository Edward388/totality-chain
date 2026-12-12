/-
  bsd/CongruentPoints150.lean — T39 goal G211: points for congruent curves in 28801–29000 with Tunnell A = 2B
  (n = 28806, 28815, 28826, 28831, 28839, 28855, 28866, 28885, 28886, 28891, 28897, 28905, 28913, 28914, 28918, 28927, 28938, 28946, 28990, 28999), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints150
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (28806, false, 2509056, 25, 28239643872),
   (28815, true, 55353615, 1, 411830895600),
   (28826, false, 89383, 2, 21777021),
   (28831, false, 12100, 1, 2878590),
   (28839, false, 1764, 1, 1208970),
   (28855, true, 1151329, 2, 1229152617),
   (28866, true, 1441602, 7, 334451664),
   (28885, false, 6084, 1, 2202486),
   (28886, true, 22013360161, 826, 1455029534305425),
   (28891, true, 7766571938449, 16306, 3191036994364705425),
   (28897, true, 87479100, 49, 498330525090),
   (28905, true, 1050625, 6, 148558375),
   (28913, true, 15250969752001, 21395, 29595465422793095124),
   (28914, true, 3669708, 11, 2121615468),
   (28918, true, 8646102, 17, 6515934480),
   (28927, true, 357060027025, 919, 212859425324866320),
   (28938, true, 80613, 1, 21362445),
   (28946, true, 30258, 1, 1533072),
   (28990, true, 3917173264225, 11542, 1296832720650291825),
   (28999, true, 113209088, 61, 364370379408)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 20 := rfl

end CongruentPoints150

#print axioms CongruentPoints150.on_curve
#print axioms CongruentPoints150.indep
#print axioms CongruentPoints150.count
