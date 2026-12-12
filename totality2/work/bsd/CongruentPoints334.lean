/-
  bsd/CongruentPoints334.lean — T39 goal G427: points for congruent curves in 65601–65800 with Tunnell A = 2B
  (n = 65605, 65631, 65639, 65641, 65661, 65667, 65669, 65670, 65685, 65705, 65719, 65749, 65751, 65759, 65765, 65778), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints334
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (65605, true, 132845, 1, 42102900),
   (65631, true, 35645148, 23, 48201730038),
   (65639, true, 2155652041, 41, 99953571354120),
   (65641, true, 3147322201, 119, 168691409663400),
   (65661, false, 842978823, 422, 338617367180091),
   (65667, true, 650475, 1, 521941140),
   (65669, true, 5055352201, 264, 152641738855205),
   (65670, true, 34848880, 23, 16291851400),
   (65685, true, 8843164, 7, 24493700638),
   (65705, true, 339708294025, 299, 197967677953850700),
   (65719, true, 5647372201, 289, 99826822400760),
   (65749, true, 68413, 1, 4944828),
   (65751, false, 7041049764, 769, 3208734194535450),
   (65759, false, 29241, 1, 10071900),
   (65765, true, 91035, 1, 18992400),
   (65778, true, 481650, 1, 331138080)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints334

#print axioms CongruentPoints334.on_curve
#print axioms CongruentPoints334.indep
#print axioms CongruentPoints334.count
