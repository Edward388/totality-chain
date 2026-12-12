/-
  bsd/CongruentPoints151.lean — T39 goal G212: points for congruent curves in 29001–29200 with Tunnell A = 2B
  (n = 29022, 29029, 29039, 29041, 29045, 29055, 29058, 29062, 29078, 29154, 29185, 29190), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints151
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (29022, false, 28322, 1, 1066240),
   (29029, true, 2551785313, 278, 61421541709143),
   (29039, false, 725904, 5, 8650356),
   (29041, true, 1651225, 3, 2095074280),
   (29045, true, 34651600981854025, 116762, 6449953721526080889252675),
   (29055, true, 555025, 4, 225895175),
   (29058, true, 20224368, 23, 59105715480),
   (29062, true, 1587762, 7, 884834280),
   (29078, true, 513422, 1, 367294200),
   (29154, true, 33282, 1, 2928816),
   (29185, true, 28201144465, 142, 4734842338604625),
   (29190, true, 889350, 1, 838252800)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints151

#print axioms CongruentPoints151.on_curve
#print axioms CongruentPoints151.indep
#print axioms CongruentPoints151.count
