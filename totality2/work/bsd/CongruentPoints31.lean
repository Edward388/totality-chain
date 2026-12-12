/-
  bsd/CongruentPoints31.lean — T39 goal G83: points for congruent curves in 5601–5800 with Tunnell A = 2B
  (n = 5602, 5605, 5610, 5614, 5621, 5622, 5629, 5654, 5655, 5657, 5666, 5685, 5693, 5694, 5709, 5718, 5719, 5726, 5735, 5738, 5747, 5790, 5794), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints31
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (5602, false, 4802, 1, 199920),
   (5605, true, 159460455625, 5302, 9793187335600125),
   (5610, true, 69360, 1, 18207000),
   (5614, true, 13552, 1, 1435896),
   (5621, true, 432817, 2, 284360769),
   (5622, false, 164738, 11, 267885800),
   (5629, true, 26590492620409, 6336, 137111502963036053555),
   (5654, true, 1453078, 9, 1662321232),
   (5655, true, 142129, 3, 50029408),
   (5657, true, 50837193937160401, 30885, 11462315380656328407460024),
   (5666, false, 1058, 1, 181056),
   (5685, false, 8147535, 38, 2865290175),
   (5693, true, 23141728042225, 56882, 67389614641126167585),
   (5694, true, 10807212, 37, 24608021724),
   (5709, false, 180708, 17, 697149486),
   (5718, false, 14412219, 1625, 57321310417821),
   (5719, true, 51772, 3, 1268414),
   (5726, true, 80802, 1, 22910784),
   (5735, true, 198025, 3, 85075100),
   (5738, true, 93100, 1, 28352940),
   (5747, true, 674041, 10, 289163589),
   (5790, false, 16854, 5, 18664056),
   (5794, true, 8544355763329, 8854, 24940461176700865185)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
theorem count : pts.length = 23 := rfl

end CongruentPoints31

#print axioms CongruentPoints31.on_curve
#print axioms CongruentPoints31.indep
#print axioms CongruentPoints31.count
