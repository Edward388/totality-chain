/-
  bsd/CongruentPoints403.lean — T39 goal G615: points for congruent curves in 79401–79600 with Tunnell A = 2B
  (n = 79410, 79417, 79422, 79441, 79481, 79534), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints403
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (79410, false, 79350, 1, 869400),
   (79417, true, 106709333860441, 32895, 653487092800157323864),
   (79422, true, 22639393, 16, 47378361905),
   (79441, false, 61009, 1, 12567360),
   (79481, true, 11463770761, 359, 551035041156600),
   (79534, true, 2090608, 3, 2840090968)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints403

#print axioms CongruentPoints403.on_curve
#print axioms CongruentPoints403.indep
#print axioms CongruentPoints403.count
