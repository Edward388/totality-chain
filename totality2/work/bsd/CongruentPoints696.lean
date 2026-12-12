/-
  bsd/CongruentPoints696.lean — T39 goal G841: points for congruent curves in 138001–138200 with Tunnell A = 2B
  (n = 138030, 138047, 138054, 138065, 138110, 138151, 138166, 138187, 138190), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints696
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (138030, true, 6985350, 7, 4616213400),
   (138047, true, 3284779969, 5, 188260490454828),
   (138054, false, 829310100, 313, 388756970998740),
   (138065, false, 137641, 1, 4011252),
   (138110, true, 1220242178761225, 91506, 13602416460899225311675),
   (138151, true, 37908479401, 275, 7094972336911524),
   (138166, false, 53576438, 41, 1654177771056),
   (138187, true, 3464251, 5, 479088876),
   (138190, true, 11299690, 9, 5197857400)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints696

#print axioms CongruentPoints696.on_curve
#print axioms CongruentPoints696.indep
#print axioms CongruentPoints696.count
