/-
  bsd/CongruentPoints972.lean — T39 goal G882: points for congruent curves in 193201–193400 with Tunnell A = 2B
  (n = 193234, 193242, 193245, 193247, 193291, 193349, 193386), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints972
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (193234, false, 2237306702, 177, 266074706194928),
   (193242, false, 6845643, 23, 266862980475),
   (193245, false, 266955, 7, 4890471300),
   (193247, true, 330975843025, 889, 168927635598404880),
   (193291, true, 4284919040059849, 71842, 272779723327375723732995),
   (193349, true, 5114109169, 162, 45571672479905),
   (193386, true, 1023414, 1, 1016673840)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints972

#print axioms CongruentPoints972.on_curve
#print axioms CongruentPoints972.indep
#print axioms CongruentPoints972.count
