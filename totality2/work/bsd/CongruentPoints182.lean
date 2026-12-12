/-
  bsd/CongruentPoints182.lean — T39 goal G246: points for congruent curves in 35201–35400 with Tunnell A = 2B
  (n = 35209, 35239, 35245, 35249, 35255, 35263, 35269, 35282, 35286, 35294, 35295, 35302, 35310, 35315, 35345, 35346, 35353, 35371, 35377, 35386, 35394), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints182
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (35209, false, 7630352, 27, 67695803972),
   (35239, true, 49818114319, 927, 8829379623476620),
   (35245, true, 4269680, 1, 8822226300),
   (35249, false, 1096209, 221, 1802511074820),
   (35255, true, 132055, 1, 46246200),
   (35263, true, 9625289741490721, 14805, 944323021282150597935644),
   (35269, true, 229957, 1, 108968496),
   (35282, false, 23, 6, 6091435),
   (35286, false, 14400, 1, 3865680),
   (35294, false, 2733122, 9, 1386003808),
   (35295, true, 24139274055, 577, 3276113972566500),
   (35302, true, 1190502, 1, 1298387040),
   (35310, true, 2747760, 1, 4554412200),
   (35315, true, 47765974235, 587, 10095024458778000),
   (35345, true, 361038748225, 2812, 137330283756671775),
   (35346, true, 2279817, 2, 3435684219),
   (35353, true, 34717005625, 511, 6235770639556200),
   (35371, true, 11902912, 9, 39858388696),
   (35377, true, 2512225, 7, 2882062560),
   (35386, false, 1690000, 17, 13111729800),
   (35394, true, 2167362, 1, 3190356864)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 21 := rfl

end CongruentPoints182

#print axioms CongruentPoints182.on_curve
#print axioms CongruentPoints182.indep
#print axioms CongruentPoints182.count
