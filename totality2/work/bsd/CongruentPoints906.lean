/-
  bsd/CongruentPoints906.lean — T39 goal G876: points for congruent curves in 180001–180200 with Tunnell A = 2B
  (n = 180030, 180057, 180069, 180110, 180115, 180121, 180133), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints906
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (180030, false, 176400, 1, 15107400),
   (180057, false, 436357823, 56, 7486122302945),
   (180069, true, 13349617, 8, 24618571831),
   (180110, true, 1705690, 3, 693261800),
   (180115, true, 2254421, 1, 3374131644),
   (180121, false, 5507600, 17, 121478340060),
   (180133, true, 184525, 1, 17191020)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints906

#print axioms CongruentPoints906.on_curve
#print axioms CongruentPoints906.indep
#print axioms CongruentPoints906.count
