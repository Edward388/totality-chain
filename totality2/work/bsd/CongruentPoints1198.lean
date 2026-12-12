/-
  bsd/CongruentPoints1198.lean — T39 goal G905: points for congruent curves in 238401–238600 with Tunnell A = 2B
  (n = 238418, 238441, 238465, 238485, 238539), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1198
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (238418, true, 255600, 1, 46578840),
   (238441, false, 195223, 1, 60488736),
   (238465, true, 156843438265, 478, 58246991182373925),
   (238485, false, 66560, 1, 59082400),
   (238539, true, 96184888275, 593, 14597345218817340)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 5 := rfl

end CongruentPoints1198

#print axioms CongruentPoints1198.on_curve
#print axioms CongruentPoints1198.indep
#print axioms CongruentPoints1198.count
