/-
  bsd/CongruentPoints499.lean — T39 goal G755: points for congruent curves in 98601–98800 with Tunnell A = 2B
  (n = 98605, 98617, 98618, 98630, 98670, 98673, 98679, 98698, 98714, 98753, 98769, 98798), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints499
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (98605, true, 27311755384225, 2838, 142672650953292966025),
   (98617, true, 37731696934855225, 115839, 7324740575546798536739360),
   (98618, true, 28938650, 17, 26983878480),
   (98630, true, 32268599566, 571, 480757124009064),
   (98670, true, 250470, 1, 115216200),
   (98673, true, 12000439147225, 8671, 32675574602885768540),
   (98679, true, 695452, 1, 574095626),
   (98698, true, 12283953889, 350, 240668748879537),
   (98714, false, 94178, 1, 9077544),
   (98753, false, 2464900, 313, 15189329778510),
   (98769, false, 16400, 1, 12473020),
   (98798, false, 42350, 1, 18369120)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints499

#print axioms CongruentPoints499.on_curve
#print axioms CongruentPoints499.indep
#print axioms CongruentPoints499.count
