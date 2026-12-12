/-
  bsd/CongruentPoints576.lean — T39 goal G786: points for congruent curves in 114001–114200 with Tunnell A = 2B
  (n = 114015, 114017, 114019, 114034, 114046, 114051, 114070, 114081, 114086, 114114, 114198), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints576
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (114015, false, 25702215, 16, 70124929875),
   (114017, true, 122942082031974529, 187695, 43084288676886824403415792),
   (114019, true, 19065177, 4, 82863614301),
   (114034, false, 80389012, 251, 64409949231012),
   (114046, true, 54652672, 7, 401915583264),
   (114051, false, 109443, 1, 10616544),
   (114070, true, 5693130, 7, 2580885600),
   (114081, true, 115521153, 31, 391382949672),
   (114086, true, 1507072, 3, 1354292576),
   (114114, true, 117117, 1, 9018009),
   (114198, false, 79350, 1, 23134320)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints576

#print axioms CongruentPoints576.on_curve
#print axioms CongruentPoints576.indep
#print axioms CongruentPoints576.count
