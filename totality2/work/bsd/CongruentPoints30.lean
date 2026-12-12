/-
  bsd/CongruentPoints30.lean — T39 goal G82: points for congruent curves in 5401–5600 with Tunnell A = 2B
  (n = 5406, 5423, 5429, 5430, 5446, 5449, 5453, 5465, 5466, 5467, 5473, 5474, 5494, 5506, 5510, 5545, 5546, 5551, 5559, 5565, 5569, 5583, 5587, 5590, 5593, 5597), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints30
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (5406, true, 137853, 1, 51143463),
   (5423, true, 3540481472, 83, 210653805712680),
   (5429, true, 124527823225, 4042, 30844436388924795),
   (5430, false, 366591246, 893, 82609846944408),
   (5446, false, 2346687, 44, 15746273823),
   (5449, true, 1488493561, 233, 56282038418760),
   (5453, false, 8155556, 525, 4292146112878),
   (5465, false, 15376, 13, 114508668),
   (5466, true, 58482, 1, 14080824),
   (5467, false, 5103, 4, 6237945),
   (5473, true, 601947877609, 9775, 231284941301315148),
   (5474, true, 15842, 1, 1871136),
   (5494, false, 45602, 3, 4081832),
   (5506, false, 94864, 113, 21654263400),
   (5510, true, 10469, 1, 910803),
   (5545, false, 17424, 13, 123676476),
   (5546, true, 62658, 1, 15622728),
   (5551, false, 90601, 325, 176483634768),
   (5559, true, 1221025, 11, 1126048040),
   (5565, true, 2696640, 17, 3554508600),
   (5569, true, 1124193841, 217, 36653234902320),
   (5583, true, 4414490942761, 25330, 5420705918193093491),
   (5587, true, 855625, 6, 769275325),
   (5590, true, 82810, 3, 18928000),
   (5593, true, 319225, 1, 180334440),
   (5597, false, 70756, 5, 32110722)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
theorem count : pts.length = 26 := rfl

end CongruentPoints30

#print axioms CongruentPoints30.on_curve
#print axioms CongruentPoints30.indep
#print axioms CongruentPoints30.count
