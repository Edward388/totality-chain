/-
  bsd/CongruentPoints323.lean — T39 goal G405: points for congruent curves in 63401–63600 with Tunnell A = 2B
  (n = 63401, 63422, 63427, 63438, 63453, 63461, 63481, 63483, 63510, 63529, 63535, 63546, 63570, 63574, 63591), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints323
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (63401, true, 5502951230569, 6460, 11319017560317554997),
   (63422, false, 62650922, 1593, 1273899553288840),
   (63427, true, 65642525, 31, 197401646520),
   (63438, true, 68280337, 32, 173789734265),
   (63453, true, 7941387, 11, 5717798640),
   (63461, true, 137834291881225, 35026, 1335343207019551652445),
   (63481, false, 222414775, 142, 18799453832445),
   (63483, true, 63525, 1, 582120),
   (63510, true, 64386, 1, 2685816),
   (63529, true, 255025, 2, 10864065),
   (63535, true, 1590121, 5, 93939456),
   (63546, true, 2289169, 6, 125904295),
   (63570, true, 67626, 1, 5998824),
   (63574, true, 106359302, 37, 630497942256),
   (63591, true, 72897, 1, 9622404)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints323

#print axioms CongruentPoints323.on_curve
#print axioms CongruentPoints323.indep
#print axioms CongruentPoints323.count
