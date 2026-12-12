/-
  bsd/CongruentPoints330.lean — T39 goal G415: points for congruent curves in 64801–65000 with Tunnell A = 2B
  (n = 64810, 64815, 64834, 64839, 64849, 64855, 64861, 64889, 64894, 64903, 64909, 64911, 64930, 64946, 64966, 64970, 64995), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints330
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (64810, false, 14400, 1, 7582800),
   (64815, true, 705037645977025, 98723, 8313564750103788191900),
   (64834, false, 776223, 4, 606290769),
   (64839, false, 1764, 1, 2722230),
   (64849, true, 19678758961, 433, 2170619278290960),
   (64855, true, 385970200225, 1769, 203962711299861900),
   (64861, true, 1195148025653569, 117030, 27640198208339254122247),
   (64889, false, 387617, 3, 271958248),
   (64894, true, 74498, 1, 9986592),
   (64903, true, 128981449, 40, 868826956293),
   (64909, true, 34412677, 23, 13392897804),
   (64911, true, 78961, 1, 12633760),
   (64930, true, 14106150, 11, 44002132200),
   (64946, true, 91854, 1, 19686240),
   (64966, false, 206459, 5, 731990589),
   (64970, true, 2029289, 2, 2866982187),
   (64995, true, 40231905, 16, 232339251375)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 17 := rfl

end CongruentPoints330

#print axioms CongruentPoints330.on_curve
#print axioms CongruentPoints330.indep
#print axioms CongruentPoints330.count
