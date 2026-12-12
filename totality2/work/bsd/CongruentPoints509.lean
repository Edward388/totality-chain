/-
  bsd/CongruentPoints509.lean — T39 goal G767: points for congruent curves in 100601–100800 with Tunnell A = 2B
  (n = 100614, 100630, 100631, 100711, 100723, 100751, 100771, 100786), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints509
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (100614, true, 82302252, 17, 698499212724),
   (100630, true, 602045, 1, 460564425),
   (100631, true, 1458583, 1, 1757359632),
   (100711, true, 1890268, 3, 2280608342),
   (100723, true, 3885996091849, 3810, 7097534759270725757),
   (100751, true, 1059247, 3, 563519404),
   (100771, true, 1219779, 1, 1342562760),
   (100786, true, 1321524225, 76, 43128846239745)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints509

#print axioms CongruentPoints509.on_curve
#print axioms CongruentPoints509.indep
#print axioms CongruentPoints509.count
