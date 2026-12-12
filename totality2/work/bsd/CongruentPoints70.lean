/-
  bsd/CongruentPoints70.lean — T39 goal G124: points for congruent curves in 13201–13400 with Tunnell A = 2B
  (n = 13202, 13205, 13210, 13215, 13242, 13251, 13258, 13271, 13286, 13299, 13317, 13323, 13335, 13345, 13346, 13359, 13362, 13363, 13366, 13369, 13395, 13398), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints70
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (13202, true, 826898, 7, 468361200),
   (13205, true, 30630966975625, 42862, 103501379549239732125),
   (13210, true, 1745041, 6, 2217947111),
   (13215, true, 2088025, 9, 2590567100),
   (13242, true, 126150, 1, 44557920),
   (13251, true, 35301, 1, 6147540),
   (13258, false, 8485407, 64, 156245205585),
   (13271, true, 332929, 5, 15980592),
   (13286, false, 53439650, 399, 15457283970920),
   (13299, false, 11892243, 31, 16142438664),
   (13317, true, 931225, 4, 874792765),
   (13323, true, 1034266626121, 5300, 980563885217830331),
   (13335, true, 42135, 1, 8204400),
   (13345, true, 24649, 1, 3253668),
   (13346, true, 29138978, 31, 141237916512),
   (13359, true, 271633, 2, 138804463),
   (13362, true, 2625633, 4, 4240397295),
   (13363, true, 14812, 1, 777630),
   (13366, true, 2178658, 1, 3215699208),
   (13369, true, 212521, 3, 80757980),
   (13395, false, 11265005, 29, 219596300),
   (13398, true, 13552, 1, 237160)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 22 := rfl

end CongruentPoints70

#print axioms CongruentPoints70.on_curve
#print axioms CongruentPoints70.indep
#print axioms CongruentPoints70.count
