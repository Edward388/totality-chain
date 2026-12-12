/-
  bsd/CongruentPoints575.lean — T39 goal G784: points for congruent curves in 113801–114000 with Tunnell A = 2B
  (n = 113801, 113849, 113854, 113855, 113918, 113919, 113945, 113953, 113955, 113971, 113979), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints575
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (113801, true, 1046735656201, 1201, 1057666455621648600),
   (113849, true, 1221025, 3, 733817240),
   (113854, true, 14524237, 3, 55214924401),
   (113855, false, 74529, 1, 23497656),
   (113918, true, 126400, 1, 19471920),
   (113919, true, 900601, 2, 737197435),
   (113945, true, 230082415745, 332, 110198869225269825),
   (113953, true, 1221025, 1, 1343344080),
   (113955, true, 515205, 1, 360643500),
   (113971, true, 635209, 2, 352540995),
   (113979, false, 112896, 1, 5266800)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints575

#print axioms CongruentPoints575.on_curve
#print axioms CongruentPoints575.indep
#print axioms CongruentPoints575.count
