/-
  bsd/CongruentPoints708.lean — T39 goal G842: points for congruent curves in 140401–140600 with Tunnell A = 2B
  (n = 140406, 140415, 140442, 140455, 140485), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints708
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (140406, false, 133206, 1, 16199280),
   (140415, true, 234876, 1, 91249326),
   (140442, false, 28467383, 26, 483236422235),
   (140455, true, 307398970643209, 45603, 1679370522307643981348),
   (140485, true, 563680902061225, 57354, 7663128583673379286925)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 5 := rfl

end CongruentPoints708

#print axioms CongruentPoints708.on_curve
#print axioms CongruentPoints708.indep
#print axioms CongruentPoints708.count
