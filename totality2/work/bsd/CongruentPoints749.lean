/-
  bsd/CongruentPoints749.lean — T39 goal G846: points for congruent curves in 148601–148800 with Tunnell A = 2B
  (n = 148601, 148610, 148614, 148630, 148673, 148681, 148694, 148695, 148722, 148733, 148741, 148774), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints749
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (148601, true, 1316893045138441, 49203, 45970968306141780684740),
   (148610, true, 4693374, 1, 10162719168),
   (148614, true, 284350, 1, 129270680),
   (148630, true, 161482401, 32, 685809043599),
   (148673, true, 346665145617, 589, 201838695626726340),
   (148681, true, 724215968610121, 57960, 14112775610051883807419),
   (148694, true, 29228992, 11, 124537427664),
   (148695, true, 646585545, 47, 14161895395200),
   (148722, true, 804972, 1, 709789500),
   (148733, false, 67600, 1, 34445580),
   (148741, true, 18053109, 7, 70176942240),
   (148774, false, 181510850, 57, 6035620923640)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints749

#print axioms CongruentPoints749.on_curve
#print axioms CongruentPoints749.indep
#print axioms CongruentPoints749.count
