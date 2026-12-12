/-
  bsd/CongruentPoints651.lean — T39 goal G835: points for congruent curves in 129001–129200 with Tunnell A = 2B
  (n = 129005, 129010, 129030, 129065, 129090, 129129, 129161, 129191), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints651
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (129005, true, 167445, 1, 43682100),
   (129010, true, 159790, 1, 37688400),
   (129030, true, 872850, 1, 806513400),
   (129065, false, 3974774375, 1437, 16800799871784500),
   (129090, false, 123210, 1, 13519800),
   (129129, false, 8578479, 32, 386467520985),
   (129161, true, 370369601610121, 53480, 511499408101340186331),
   (129191, true, 20039419324681, 1897, 89683137638966812200)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints651

#print axioms CongruentPoints651.on_curve
#print axioms CongruentPoints651.indep
#print axioms CongruentPoints651.count
