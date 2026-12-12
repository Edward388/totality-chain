/-
  bsd/CongruentPoints547.lean — T39 goal G781: points for congruent curves in 108201–108400 with Tunnell A = 2B
  (n = 108205, 108206, 108214, 108245, 108257, 108262, 108309, 108335, 108353, 108385), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints547
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (108205, true, 137275, 1, 31298700),
   (108206, false, 922082, 3, 300845888),
   (108214, true, 47992909, 13, 307394582145),
   (108245, true, 2498754255226681, 42024, 124540522428100796685971),
   (108257, true, 1090213748008225, 7616, 35996500177192835593935),
   (108262, true, 129437, 1, 25524345),
   (108309, true, 65996284, 7, 534404909690),
   (108335, false, 108241, 1, 1484448),
   (108353, true, 314847, 1, 165873240),
   (108385, true, 44329465, 11, 281935397400)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints547

#print axioms CongruentPoints547.on_curve
#print axioms CongruentPoints547.indep
#print axioms CongruentPoints547.count
