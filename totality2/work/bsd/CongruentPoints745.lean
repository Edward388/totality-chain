/-
  bsd/CongruentPoints745.lean — T39 goal G845: points for congruent curves in 147801–148000 with Tunnell A = 2B
  (n = 147805, 147806, 147815, 147819, 147890, 147895, 147929, 147934, 147966, 147977), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints745
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (147805, false, 51005, 1, 31330200),
   (147806, true, 570493225, 62, 1229466593355),
   (147815, true, 257695323769, 783, 122459696489828672),
   (147819, true, 388470621, 47, 4147755283980),
   (147890, false, 3085726, 5, 3577631232),
   (147895, false, 143055, 1, 14193300),
   (147929, false, 10000, 13, 2499999900),
   (147934, true, 1211913, 2, 1164312507),
   (147966, true, 926718, 1, 880671168),
   (147977, true, 26462433547225, 5383, 134328169677209135160)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints745

#print axioms CongruentPoints745.on_curve
#print axioms CongruentPoints745.indep
#print axioms CongruentPoints745.count
