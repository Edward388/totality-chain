/-
  bsd/CongruentPoints1075.lean — T39 goal G892: points for congruent curves in 213801–214000 with Tunnell A = 2B
  (n = 213817, 213826, 213839, 213855, 213865, 213870, 213911, 213913, 213931, 213961, 213979, 213985, 213991), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1075
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (213817, false, 41616, 5, 1090433652),
   (213826, true, 3433609, 4, 540084645),
   (213839, true, 232691429161, 855, 83144409084183284),
   (213855, false, 210681, 1, 16848972),
   (213865, false, 65025, 1, 51953700),
   (213870, false, 129600, 1, 61246800),
   (213911, true, 79512889, 7, 702829023000),
   (213913, false, 15463, 1, 26530560),
   (213931, true, 710803, 1, 571485612),
   (213961, false, 82108543, 46, 4034429993319),
   (213979, true, 2145591406839841, 61248, 92167728079440882694735),
   (213985, true, 1705616073801025, 88368, 14121916559652956320225),
   (213991, true, 31883803036, 339, 3623532677649530)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints1075

#print axioms CongruentPoints1075.on_curve
#print axioms CongruentPoints1075.indep
#print axioms CongruentPoints1075.count
