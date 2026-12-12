/-
  bsd/CongruentPoints52.lean — T39 goal G106: points for congruent curves in 9601–9800 with Tunnell A = 2B
  (n = 9601, 9605, 9614, 9615, 9618, 9634, 9641, 9645, 9646, 9654, 9669, 9685, 9687, 9690, 9695, 9709, 9730, 9731, 9735, 9779, 9782, 9790, 9797, 9798), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints52
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (9601, true, 1938067701025, 5712, 2662595157597916465),
   (9605, false, 196, 1, 134442),
   (9614, false, 1778498, 43, 23587568304),
   (9615, true, 264160021225, 1079, 135647045729143300),
   (9618, true, 2202522, 11, 2775177720),
   (9634, false, 3362, 1, 523488),
   (9641, true, 48841, 1, 10581480),
   (9645, true, 18605205, 31, 69583466700),
   (9646, true, 229957, 3, 102113011),
   (9654, false, 219024, 5, 47446776),
   (9669, true, 2833017, 2, 4767967611),
   (9685, false, 1764, 1, 399966),
   (9687, false, 8100, 1, 478170),
   (9690, true, 86640, 1, 25342200),
   (9695, true, 27667105562209, 48613, 81577442784534486348),
   (9709, false, 1790731, 47, 28600015620),
   (9730, true, 19845, 1, 2436525),
   (9731, true, 1465237, 7, 1677085236),
   (9735, true, 17340, 1, 1889550),
   (9779, false, 48223, 4, 32686479),
   (9782, true, 1410433, 12, 85184065),
   (9790, true, 231489, 4, 82006113),
   (9797, true, 17397215974009, 23530, 68946593808247574277),
   (9798, true, 118098, 1, 40444920)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 24 := rfl

end CongruentPoints52

#print axioms CongruentPoints52.on_curve
#print axioms CongruentPoints52.indep
#print axioms CongruentPoints52.count
