/-
  bsd/CongruentPoints268.lean — T39 goal G340: points for congruent curves in 52401–52600 with Tunnell A = 2B
  (n = 52455, 52471, 52486, 52494, 52499, 52505, 52535, 52539, 52566, 52581), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints268
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (52455, true, 938319631561, 3129, 760692974708882384),
   (52471, true, 916696729, 105, 21530310895808),
   (52486, true, 53138, 1, 1912968),
   (52494, true, 35328462, 7, 209427122736),
   (52499, true, 11656188, 11, 33366587142),
   (52505, false, 44100, 1, 5983950),
   (52535, true, 712975, 3, 450600200),
   (52539, true, 133563, 1, 44877168),
   (52566, true, 3040578, 1, 5301140472),
   (52581, false, 21248708, 33, 245104207894)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints268

#print axioms CongruentPoints268.on_curve
#print axioms CongruentPoints268.indep
#print axioms CongruentPoints268.count
