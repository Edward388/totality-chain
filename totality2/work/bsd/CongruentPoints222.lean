/-
  bsd/CongruentPoints222.lean — T39 goal G291: points for congruent curves in 43201–43400 with Tunnell A = 2B
  (n = 43203, 43214, 43215, 43217, 43230, 43279, 43289, 43298, 43301, 43310, 43327, 43351, 43355, 43393), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints222
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (43203, false, 1656147, 7, 1696893120),
   (43214, true, 786258, 1, 696130512),
   (43215, true, 105625, 1, 31323500),
   (43217, true, 1015378225, 113, 27159522981360),
   (43230, true, 167445, 1, 66195675),
   (43279, true, 76505897965225, 22533, 640982258354860774120),
   (43289, true, 25670377, 8, 129301688949),
   (43298, false, 810000, 17, 11238190200),
   (43301, true, 34907443, 9, 205198270228),
   (43310, true, 307501, 1, 168818049),
   (43327, true, 62183083708, 27, 15506305171615090),
   (43351, true, 409948, 1, 261006438),
   (43355, true, 44109, 1, 1705548),
   (43393, false, 22004703, 652, 86531117903055)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints222

#print axioms CongruentPoints222.on_curve
#print axioms CongruentPoints222.indep
#print axioms CongruentPoints222.count
