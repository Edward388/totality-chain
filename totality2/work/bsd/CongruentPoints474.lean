/-
  bsd/CongruentPoints474.lean — T39 goal G718: points for congruent curves in 93601–93800 with Tunnell A = 2B
  (n = 93610, 93621, 93630, 93661, 93666, 93670, 93702, 93765), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints474
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (93610, true, 139150, 1, 38405400),
   (93621, false, 38148, 1, 16698726),
   (93630, false, 42897583220, 1979, 75427687065510100),
   (93661, true, 352594877209, 1830, 95635835731307573),
   (93666, true, 9413433, 4, 28513288557),
   (93670, false, 37026, 1, 16556232),
   (93702, false, 247280354, 55, 2178685790056),
   (93765, true, 117596115, 23, 1156241186100)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints474

#print axioms CongruentPoints474.on_curve
#print axioms CongruentPoints474.indep
#print axioms CongruentPoints474.count
