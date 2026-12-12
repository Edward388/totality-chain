/-
  bsd/CongruentPoints46.lean — T39 goal G100: points for congruent curves in 8401–8600 with Tunnell A = 2B
  (n = 8430, 8437, 8439, 8445, 8446, 8455, 8463, 8494, 8498, 8502, 8510, 8515, 8521, 8534, 8535, 8547, 8554, 8555, 8571, 8574, 8578, 8593), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints46
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (8430, true, 3553245, 1, 6697866825),
   (8437, true, 5475613, 1, 12812934420),
   (8439, false, 225, 1, 126540),
   (8445, false, 367205, 9, 349725500),
   (8446, true, 452025, 2, 303059085),
   (8455, true, 291214225, 122, 4481600316975),
   (8463, true, 4914975, 23, 4496745240),
   (8494, true, 954962, 7, 839913264),
   (8498, true, 13552, 1, 1228920),
   (8502, false, 6627, 1, 433575),
   (8510, true, 855625, 8, 610402875),
   (8515, true, 34385, 2, 874575),
   (8521, false, 5929, 1, 471240),
   (8534, true, 1075369, 4, 1106131605),
   (8535, true, 1452025, 13, 200969900),
   (8547, true, 34225, 2, 294335),
   (8554, true, 270494, 5, 86145528),
   (8555, true, 34225, 2, 108225),
   (8571, true, 60777003, 71, 333230598792),
   (8574, false, 365403, 13, 847595709),
   (8578, true, 11606562, 23, 36394401120),
   (8593, true, 61104128849569, 8755, 477617909248631367372)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 22 := rfl

end CongruentPoints46

#print axioms CongruentPoints46.on_curve
#print axioms CongruentPoints46.indep
#print axioms CongruentPoints46.count
