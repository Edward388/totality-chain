/-
  bsd/CongruentPoints989.lean — T39 goal G884: points for congruent curves in 196601–196800 with Tunnell A = 2B
  (n = 196633, 196685, 196726, 196730, 196742, 196757), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints989
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (196633, false, 484375, 7, 6697209000),
   (196685, true, 11132371, 1, 37137589656),
   (196726, true, 716224, 1, 582827280),
   (196730, true, 26134596850, 201, 4024847845442600),
   (196742, true, 120209362, 17, 1161222436920),
   (196757, true, 264275, 1, 90699180)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints989

#print axioms CongruentPoints989.on_curve
#print axioms CongruentPoints989.indep
#print axioms CongruentPoints989.count
