/-
  bsd/CongruentPoints290.lean — T39 goal G363: points for congruent curves in 56801–57000 with Tunnell A = 2B
  (n = 56805, 56814, 56839, 56865, 56869, 56899, 56901, 56902, 56929, 56973, 56978, 56990, 56994), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints290
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (56805, true, 292681, 2, 99804221),
   (56814, true, 31645398, 19, 135568885032),
   (56839, true, 1628041801, 71, 64664522711880),
   (56865, true, 25038960, 1, 125291990700),
   (56869, true, 35044099525, 63, 6560143647098840),
   (56899, true, 2459068921, 152, 103055215886835),
   (56901, true, 22198914049, 474, 2703940701385625),
   (56902, false, 20713823, 24, 115602885775),
   (56929, true, 5012781601, 287, 125450207518560),
   (56973, false, 525, 1, 1305360),
   (56978, true, 48787442, 17, 320773825680),
   (56990, true, 193210, 1, 81148200),
   (56994, true, 62658, 1, 6516432)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints290

#print axioms CongruentPoints290.on_curve
#print axioms CongruentPoints290.indep
#print axioms CongruentPoints290.count
