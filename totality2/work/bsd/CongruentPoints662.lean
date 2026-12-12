/-
  bsd/CongruentPoints662.lean — T39 goal G836: points for congruent curves in 131201–131400 with Tunnell A = 2B
  (n = 131215, 131230, 131234, 131246, 131306, 131334, 131345, 131370, 131395, 131399), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints662
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (131215, true, 5391729, 4, 11531553033),
   (131230, false, 539, 1, 3046659),
   (131234, false, 9216, 1, 12567360),
   (131246, true, 7493342335609, 5236, 17992661429924603955),
   (131306, true, 537993, 2, 85462917),
   (131334, true, 146202, 1, 24561936),
   (131345, true, 1221025, 2, 1217947575),
   (131370, true, 3420150, 1, 6320437200),
   (131395, false, 508805, 3, 761453000),
   (131399, false, 76176, 1, 29549940)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints662

#print axioms CongruentPoints662.on_curve
#print axioms CongruentPoints662.indep
#print axioms CongruentPoints662.count
