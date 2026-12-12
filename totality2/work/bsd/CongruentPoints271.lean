/-
  bsd/CongruentPoints271.lean — T39 goal G343: points for congruent curves in 53001–53200 with Tunnell A = 2B
  (n = 53021, 53061, 53071, 53074, 53079, 53095, 53105, 53110, 53151, 53159, 53162, 53179, 53191, 53193, 53195), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints271
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (53021, true, 2053489, 4, 2679803145),
   (53061, true, 73947, 1, 14005656),
   (53071, true, 42498337, 12, 272533591729),
   (53074, true, 58482, 1, 5939856),
   (53079, true, 115508261865529, 15282, 1234252941581412507365),
   (53095, true, 1289344353049, 4901, 215261589774693132),
   (53105, true, 64220, 1, 9151350),
   (53110, false, 72656514, 37, 23225993784),
   (53151, false, 52983, 1, 971964),
   (53159, true, 203262049, 58, 1377583979415),
   (53162, true, 87362, 1, 20490360),
   (53179, true, 208097024, 59, 1371294357840),
   (53191, true, 1530169, 5, 936463428),
   (53193, true, 1266993, 1, 1424879820),
   (53195, true, 580087225, 58, 13290006298725)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints271

#print axioms CongruentPoints271.on_curve
#print axioms CongruentPoints271.indep
#print axioms CongruentPoints271.count
