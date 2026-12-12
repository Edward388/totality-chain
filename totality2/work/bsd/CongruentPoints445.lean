/-
  bsd/CongruentPoints445.lean — T39 goal G670: points for congruent curves in 87801–88000 with Tunnell A = 2B
  (n = 87801, 87806, 87815, 87819, 87841, 87843, 87870, 87949, 87953, 87990), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints445
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (87801, true, 89383, 1, 5005448),
   (87806, false, 1177698996, 697, 1463326783087020),
   (87815, true, 21790665, 4, 101508181125),
   (87819, true, 7686554929, 228, 542172495944105),
   (87841, true, 354393, 2, 27524523),
   (87843, true, 11342961, 10, 24169180959),
   (87870, true, 459045, 1, 305264925),
   (87949, true, 80767934809, 822, 15545450311924715),
   (87953, true, 7650225, 1, 21158389560),
   (87990, true, 3793125, 1, 7385482125)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints445

#print axioms CongruentPoints445.on_curve
#print axioms CongruentPoints445.indep
#print axioms CongruentPoints445.count
