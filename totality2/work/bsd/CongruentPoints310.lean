/-
  bsd/CongruentPoints310.lean — T39 goal G385: points for congruent curves in 60801–61000 with Tunnell A = 2B
  (n = 60819, 60826, 60847, 60855, 60874, 60879, 60911, 60926, 60959, 60963, 60965, 60970, 60977, 60990), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints310
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (60819, true, 10189947, 11, 22499402976),
   (60826, true, 263767257, 38, 4039339876221),
   (60847, false, 1290496, 5, 914881008),
   (60855, true, 1155850761025, 3977, 688030328263426300),
   (60874, true, 19528409637, 503, 1677786775928109),
   (60879, true, 1277679, 1, 1442577240),
   (60911, true, 1751697, 1, 2316998544),
   (60926, true, 162854009, 50, 735480000723),
   (60959, false, 442223, 7, 1964454864),
   (60963, true, 391003725, 41, 7461360161640),
   (60965, false, 23716, 1, 8649102),
   (60970, true, 583570, 3, 151728200),
   (60977, true, 3114223, 1, 5494665960),
   (60990, false, 17620011, 329, 27710985426363)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints310

#print axioms CongruentPoints310.on_curve
#print axioms CongruentPoints310.indep
#print axioms CongruentPoints310.count
