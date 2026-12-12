/-
  bsd/CongruentPoints63.lean — T39 goal G117: points for congruent curves in 11801–12000 with Tunnell A = 2B
  (n = 11811, 11814, 11815, 11819, 11822, 11845, 11886, 11894, 11895, 11903, 11910, 11914, 11917, 11926, 11935, 11958, 11966, 11974, 11978, 11990, 11991), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints63
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (11811, true, 1499997, 11, 557998884),
   (11814, false, 10658, 1, 526184),
   (11815, true, 62594535721, 393, 15653808014903056),
   (11819, true, 6384919275, 157, 509660032058940),
   (11822, true, 28750, 1, 4443600),
   (11845, false, 39605, 7, 115237200),
   (11886, false, 3880898, 19, 3605685776),
   (11894, false, 95779, 5, 87119769),
   (11895, true, 1075369, 6, 1022928947),
   (11903, true, 70980625, 23, 595654105200),
   (11910, false, 778410, 11, 1070020800),
   (11914, false, 567, 2, 1134693),
   (11917, true, 8353817, 26, 6390670005),
   (11926, true, 932908, 7, 702384852),
   (11935, false, 58609375, 1823, 303653877780000),
   (11958, true, 1524258, 1, 1881803880),
   (11966, true, 13122, 1, 616896),
   (11974, false, 1563331427, 1769, 1480274103303303),
   (11978, true, 319225, 2, 178319085),
   (11990, false, 145728110, 147, 2586067490600),
   (11991, false, 52983, 218, 131170647069)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 21 := rfl

end CongruentPoints63

#print axioms CongruentPoints63.on_curve
#print axioms CongruentPoints63.indep
#print axioms CongruentPoints63.count
