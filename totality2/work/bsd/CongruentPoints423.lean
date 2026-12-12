/-
  bsd/CongruentPoints423.lean — T39 goal G641: points for congruent curves in 83401–83600 with Tunnell A = 2B
  (n = 83405, 83410, 83415, 83419, 83426, 83433, 83446, 83505, 83510, 83559, 83569, 83585, 83589), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints423
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (83405, false, 18605, 1, 11089800),
   (83410, true, 1187500, 3, 1002677500),
   (83415, true, 34617225, 11, 194825742300),
   (83419, false, 72214079, 180, 22959681333281),
   (83426, false, 647150, 3, 306273520),
   (83433, true, 131383, 1, 36787240),
   (83446, false, 12150611, 25, 176793505713),
   (83505, true, 85849, 1, 5837732),
   (83510, true, 212940, 1, 90390300),
   (83559, false, 6681983, 13, 32158214704),
   (83569, false, 14400, 1, 9878280),
   (83585, false, 4624, 1, 5675076),
   (83589, true, 22898337, 16, 39000541041)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints423

#print axioms CongruentPoints423.on_curve
#print axioms CongruentPoints423.indep
#print axioms CongruentPoints423.count
