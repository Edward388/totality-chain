/-
  bsd/CongruentPoints1053.lean — T39 goal G890: points for congruent curves in 209401–209600 with Tunnell A = 2B
  (n = 209417, 209418, 209442, 209454, 209489, 209495, 209530, 209535, 209586, 209593), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1053
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (209417, true, 766375961273, 284, 670744786556117715),
   (209418, true, 20025753, 2, 89537095395),
   (209442, false, 542882, 1161, 208008430446160),
   (209454, false, 776258, 3, 1513511216),
   (209489, false, 204687, 1, 20176632),
   (209495, true, 594880, 1, 429429000),
   (209530, false, 16292725751, 390, 3496142701824443),
   (209535, false, 448935, 2, 474223275),
   (209586, false, 85866870983, 1802, 197833644088499251),
   (209593, false, 105625, 1, 58835400)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints1053

#print axioms CongruentPoints1053.on_curve
#print axioms CongruentPoints1053.indep
#print axioms CongruentPoints1053.count
