/-
  bsd/CongruentPoints38.lean — T39 goal G92: points for congruent curves in 6801–7000 with Tunnell A = 2B
  (n = 6805, 6806, 6838, 6839, 6846, 6865, 6869, 6882, 6886, 6887, 6895, 6902, 6906, 6914, 6918, 6923, 6935, 6942, 6949, 6951, 6953, 6963, 6973, 6981, 6989, 6995), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints38
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (6805, true, 11868025, 38, 22927112325),
   (6806, true, 564898, 9, 92643272),
   (6838, true, 187850, 1, 81363360),
   (6839, true, 6681703, 9, 17212066928),
   (6846, true, 7350, 1, 229320),
   (6865, true, 135295230625, 1677, 49255672411121500),
   (6869, false, 592900, 73, 28182076230),
   (6882, true, 35557, 1, 6578045),
   (6886, true, 786258, 7, 629723688),
   (6887, true, 7225, 1, 185640),
   (6895, false, 1334025, 17, 1709654100),
   (6902, false, 1240354, 35, 9314500056),
   (6906, true, 19602, 1, 2568456),
   (6914, true, 2101399167831844609, 12669138, 2586807909657033231406302305),
   (6918, false, 2234498, 33, 10754805880),
   (6923, true, 7452, 1, 238050),
   (6935, true, 133225, 2, 47561325),
   (6942, true, 7550400, 31, 9716026320),
   (6949, true, 616597146169, 2910, 481964965441542053),
   (6951, false, 890531337, 1253, 324581113729188),
   (6953, false, 1040400, 13, 557116860),
   (6963, true, 1469193, 8, 1696917915),
   (6973, true, 2559091, 5, 4084309236),
   (6981, true, 4972351435129, 20378, 9008362678360702085),
   (6989, true, 1452025, 12, 1261228915),
   (6995, true, 29939045, 41, 150652736100)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 26 := rfl

end CongruentPoints38

#print axioms CongruentPoints38.on_curve
#print axioms CongruentPoints38.indep
#print axioms CongruentPoints38.count
