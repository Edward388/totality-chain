/-
  bsd/CongruentPoints1094.lean — T39 goal G894: points for congruent curves in 217601–217800 with Tunnell A = 2B
  (n = 217605, 217615, 217631, 217635, 217646, 217673, 217761, 217765, 217770), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1094
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (217605, false, 10288400, 7, 8981621900),
   (217615, true, 1276188199225, 2319, 575028112733456300),
   (217631, true, 10076364600241, 1444, 31953243822549730665),
   (217635, true, 269070285, 23, 3989227195800),
   (217646, true, 585728, 1, 416178048),
   (217673, false, 2328676, 5, 7505489082),
   (217761, true, 17222535197907649, 122997, 2218459699797021942874460),
   (217765, true, 3055353673849, 3388, 3071166050504750157),
   (217770, true, 2040850, 3, 812841400)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints1094

#print axioms CongruentPoints1094.on_curve
#print axioms CongruentPoints1094.indep
#print axioms CongruentPoints1094.count
