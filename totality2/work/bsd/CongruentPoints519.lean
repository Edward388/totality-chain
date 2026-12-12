/-
  bsd/CongruentPoints519.lean — T39 goal G772: points for congruent curves in 102601–102800 with Tunnell A = 2B
  (n = 102613, 102621, 102630, 102638, 102641, 102661, 102666, 102711, 102719, 102734, 102737, 102743, 102765, 102785, 102786, 102790), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints519
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (102613, true, 1282288, 1, 1447382580),
   (102621, false, 96123, 1, 11141676),
   (102630, true, 108045, 1, 11102175),
   (102638, true, 30558457, 6, 167686817005),
   (102641, true, 15495319, 5, 60153748872),
   (102661, true, 3850154276761, 1276, 7547576791118657085),
   (102666, true, 732108, 1, 620225892),
   (102711, true, 52485321, 5, 379783782756),
   (102719, true, 3031081, 1, 5274080940),
   (102734, false, 4757198, 7, 3590465136),
   (102737, false, 747631775, 89, 8787410909640),
   (102743, true, 281116360575625, 13041, 4704230779988188290400),
   (102765, true, 215475, 1, 87913800),
   (102785, true, 11126241361, 265, 893123371515984),
   (102786, true, 513264, 1, 360266040),
   (102790, false, 1539, 1, 4032009)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints519

#print axioms CongruentPoints519.on_curve
#print axioms CongruentPoints519.indep
#print axioms CongruentPoints519.count
