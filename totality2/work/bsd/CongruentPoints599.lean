/-
  bsd/CongruentPoints599.lean — T39 goal G806: points for congruent curves in 118601–118800 with Tunnell A = 2B
  (n = 118614, 118617, 118626, 118641, 118645, 118657, 118734, 118742, 118785), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints599
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (118614, false, 13509594, 11, 17809958880),
   (118617, true, 7346217, 7, 12177122040),
   (118626, false, 2154512, 11, 20830100408),
   (118641, true, 1432842396, 109, 9734841099990),
   (118645, true, 3045025, 2, 5248637175),
   (118657, false, 4903983, 16, 66385487385),
   (118734, false, 11903937254, 637, 5093553971135960),
   (118742, true, 146250, 1, 32650800),
   (118785, true, 177555625, 31, 1812162423500)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints599

#print axioms CongruentPoints599.on_curve
#print axioms CongruentPoints599.indep
#print axioms CongruentPoints599.count
