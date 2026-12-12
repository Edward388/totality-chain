/-
  bsd/CongruentPoints90.lean — T39 goal G144: points for congruent curves in 16801–17000 with Tunnell A = 2B
  (n = 16814, 16815, 16822, 16827, 16835, 16837, 16869, 16882, 16885, 16887, 16895, 16898, 16907, 16913, 16919, 16926, 16933, 16985, 16989, 16990, 16999), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints90
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (16814, true, 28672, 1, 3932544),
   (16815, true, 86640, 1, 25017300),
   (16822, true, 31850, 1, 4826640),
   (16827, true, 18723, 1, 1123380),
   (16835, false, 1073296, 257, 1151964035292),
   (16837, true, 1197722304025, 7686, 730249501393834955),
   (16869, false, 15987, 1, 680652),
   (16882, true, 1116018, 7, 791401680),
   (16885, true, 26257275, 37, 63819284100),
   (16887, false, 900, 1, 505890),
   (16895, true, 1473244, 9, 662223178),
   (16898, true, 132098, 1, 47616960),
   (16907, true, 70225, 2, 5014065),
   (16913, true, 1692601, 10, 86322651),
   (16919, false, 26155423, 44, 100842064239),
   (16926, true, 65598, 1, 16232112),
   (16933, false, 103581875, 479, 39526868828700),
   (16985, true, 152944, 3, 1922228),
   (16989, true, 6264412, 19, 3194300494),
   (16990, true, 28866010, 41, 22515487800),
   (16999, true, 22201, 1, 2127720)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 21 := rfl

end CongruentPoints90

#print axioms CongruentPoints90.on_curve
#print axioms CongruentPoints90.indep
#print axioms CongruentPoints90.count
