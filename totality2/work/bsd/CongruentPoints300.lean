/-
  bsd/CongruentPoints300.lean — T39 goal G374: points for congruent curves in 58801–59000 with Tunnell A = 2B
  (n = 58805, 58807, 58814, 58830, 58834, 58845, 58847, 58854, 58857, 58881, 58893, 58911, 58929, 58946, 58973, 58999), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints300
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (58805, true, 21224119225, 358, 2890522684165275),
   (58807, true, 607600, 3, 232619660),
   (58814, false, 63504, 5, 370182456),
   (58830, true, 4070400, 1, 8211268800),
   (58834, true, 31410738, 17, 148020205872),
   (58845, false, 25205, 1, 8441900),
   (58847, false, 1164241, 5, 970439652),
   (58854, true, 5028396, 7, 9237035340),
   (58857, false, 81550847, 52, 1234181553535),
   (58881, true, 2989137, 7, 1351142136),
   (58893, true, 5751883, 9, 7707523220),
   (58911, false, 126617697, 77, 3662959409388),
   (58929, true, 2009631, 5, 1937638404),
   (58946, false, 1411344, 17, 20168474040),
   (58973, false, 24548, 1, 8401230),
   (58999, true, 7687049, 1, 21312121440)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints300

#print axioms CongruentPoints300.on_curve
#print axioms CongruentPoints300.indep
#print axioms CongruentPoints300.count
