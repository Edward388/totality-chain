/-
  bsd/CongruentPoints612.lean — T39 goal G815: points for congruent curves in 121201–121400 with Tunnell A = 2B
  (n = 121231, 121278, 121290, 121295, 121301, 121317, 121323, 121330, 121334, 121335, 121346, 121381, 121390, 121399), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints612
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (121231, true, 1179247, 3, 485849764),
   (121278, true, 413772, 1, 254469780),
   (121290, true, 2840890, 3, 4420702000),
   (121295, true, 7517714004025, 7631, 7057916565941192700),
   (121301, true, 298619629985610025, 1110362, 141244837422515311997963085),
   (121317, true, 125692, 1, 11654650),
   (121323, true, 110756317791992059009, 17641120, 1095788207346961620440178849473),
   (121330, true, 1627120, 1, 2069753400),
   (121334, true, 19415294, 5, 84498648072),
   (121335, true, 7162215, 7, 10687973400),
   (121346, true, 224310529, 26, 3126798388065),
   (121381, true, 1160969329, 54, 37674497870945),
   (121390, false, 36624159, 224, 36859965739311),
   (121399, true, 4821577, 1, 10583905584)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints612

#print axioms CongruentPoints612.on_curve
#print axioms CongruentPoints612.indep
#print axioms CongruentPoints612.count
