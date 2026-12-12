/-
  bsd/CongruentPoints322.lean — T39 goal G404: points for congruent curves in 63201–63400 with Tunnell A = 2B
  (n = 63205, 63273, 63285, 63294, 63302, 63305, 63327, 63330, 63349, 63354, 63365, 63381, 63395), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints322
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (63205, true, 83205, 1, 15609000),
   (63273, true, 3552327, 7, 3268140840),
   (63285, false, 191535, 2, 72435825),
   (63294, true, 147994, 1, 51463720),
   (63302, true, 113162462, 41, 409591154280),
   (63305, true, 42055225, 22, 186814789275),
   (63327, false, 10238217, 23, 102061972980),
   (63330, true, 202005, 1, 86213925),
   (63349, false, 1825967, 6, 1846278863),
   (63354, true, 63654, 1, 1557360),
   (63365, true, 81337315, 33, 388343608100),
   (63381, true, 143559549525, 779, 52405102726639740),
   (63395, true, 855625, 2, 755896125)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints322

#print axioms CongruentPoints322.on_curve
#print axioms CongruentPoints322.indep
#print axioms CongruentPoints322.count
