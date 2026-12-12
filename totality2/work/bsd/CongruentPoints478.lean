/-
  bsd/CongruentPoints478.lean — T39 goal G723: points for congruent curves in 94401–94600 with Tunnell A = 2B
  (n = 94402, 94426, 94430, 94431, 94453, 94469, 94486, 94546, 94549, 94589, 94594, 94598), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints478
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (94402, false, 476847, 8, 4159046745),
   (94426, true, 4639058, 7, 723693048),
   (94430, true, 256880, 1, 121079400),
   (94431, false, 54756, 1, 18002790),
   (94453, true, 226630622653, 1293, 77387525066549600),
   (94469, true, 5834057161, 188, 365416533852795),
   (94486, false, 418914, 5, 1504633416),
   (94546, false, 4851776, 9, 13051418480),
   (94549, false, 2985072975, 304, 448676849410665),
   (94589, true, 95139, 1, 3150840),
   (94594, false, 11916962, 41, 547382650368),
   (94598, true, 137071337, 38, 133038723285)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints478

#print axioms CongruentPoints478.on_curve
#print axioms CongruentPoints478.indep
#print axioms CongruentPoints478.count
