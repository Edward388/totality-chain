/-
  bsd/CongruentPoints262.lean — T39 goal G334: points for congruent curves in 51201–51400 with Tunnell A = 2B
  (n = 51209, 51238, 51249, 51259, 51267, 51279, 51285, 51302, 51319, 51326, 51330, 51339, 51343, 51359, 51395), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints262
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (51209, true, 757862525809, 3843, 42509846477084120),
   (51238, true, 69938, 1, 12588840),
   (51249, true, 55473, 1, 5000688),
   (51259, true, 1511653, 1, 1857497928),
   (51267, false, 9474766463, 656, 1939361836095935),
   (51279, false, 38025, 1, 6708780),
   (51285, true, 40463865, 28, 28931663475),
   (51302, true, 11645554, 15, 5263790408),
   (51319, true, 7892723281, 276, 609145109727065),
   (51326, false, 8421875, 53, 417687356625),
   (51330, true, 525625, 2, 350802125),
   (51339, false, 20736, 1, 6762960),
   (51343, true, 1318053025, 7, 47851827904320),
   (51359, true, 707281, 3, 450220940),
   (51395, true, 46677401555, 757, 7823762376152100)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints262

#print axioms CongruentPoints262.on_curve
#print axioms CongruentPoints262.indep
#print axioms CongruentPoints262.count
