/-
  bsd/CongruentPoints450.lean — T39 goal G682: points for congruent curves in 88801–89000 with Tunnell A = 2B
  (n = 88842, 88881, 88885, 88889, 88931, 88939, 88942, 88978, 88979, 88995), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints450
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (88842, true, 3136806, 5, 3923098704),
   (88881, true, 1338649, 2, 1493195275),
   (88885, true, 122525, 1, 29519100),
   (88889, true, 4802999645720329, 13817, 332863458457942658852760),
   (88931, true, 3983020497, 164, 201000160061799),
   (88939, true, 504811, 1, 353058000),
   (88942, true, 9812992, 1, 30738617280),
   (88978, false, 18795424850, 1049, 13173666422701680),
   (88979, false, 853776, 5, 1897994868),
   (88995, true, 123420, 1, 30041550)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints450

#print axioms CongruentPoints450.on_curve
#print axioms CongruentPoints450.indep
#print axioms CongruentPoints450.count
