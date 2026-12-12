/-
  bsd/CongruentPoints408.lean — T39 goal G622: points for congruent curves in 80401–80600 with Tunnell A = 2B
  (n = 80405, 80410, 80427, 80430, 80446, 80454, 80481, 80502, 80521, 80535, 80539, 80543, 80569), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints408
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (80405, true, 4040602515625, 6478, 4468427490071098125),
   (80410, false, 86496850, 59, 2475826181400),
   (80427, false, 111492323, 51, 1868976882080),
   (80430, true, 1834854, 1, 2483045208),
   (80446, false, 36518, 1, 13697784),
   (80454, true, 6784954, 7, 14384102480),
   (80481, true, 3112897, 4, 5000268511),
   (80502, true, 453750, 1, 300801600),
   (80521, true, 3242277481, 31, 184565935836360),
   (80535, true, 2036385, 4, 2250205425),
   (80539, true, 70064215570969, 10452, 581825576791831755005),
   (80543, true, 2387788225, 168, 35704465588385),
   (80569, true, 688231, 1, 567028440)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints408

#print axioms CongruentPoints408.on_curve
#print axioms CongruentPoints408.indep
#print axioms CongruentPoints408.count
