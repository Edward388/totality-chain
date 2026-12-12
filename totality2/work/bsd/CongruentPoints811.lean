/-
  bsd/CongruentPoints811.lean — T39 goal G857: points for congruent curves in 161001–161200 with Tunnell A = 2B
  (n = 161007, 161018, 161041, 161061, 161070, 161086, 161089, 161106, 161130, 161135), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints811
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (161007, true, 15214353, 2, 59291274735),
   (161018, true, 6973318, 1, 18409559520),
   (161041, true, 75469430089, 315, 20262677984041688),
   (161061, true, 87686118108, 547, 21692553696437598),
   (161070, true, 438606, 1, 270181296),
   (161086, true, 227138, 1, 76318368),
   (161089, true, 1408781413185169, 79223, 36822540417844340787840),
   (161106, false, 4026594, 5, 185060304),
   (161130, true, 680805, 1, 545778675),
   (161135, true, 31428552961, 323, 4707611499175884)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints811

#print axioms CongruentPoints811.on_curve
#print axioms CongruentPoints811.indep
#print axioms CongruentPoints811.count
