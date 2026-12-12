/-
  bsd/CongruentPoints167.lean — T39 goal G229: points for congruent curves in 32201–32400 with Tunnell A = 2B
  (n = 32214, 32239, 32262, 32270, 32294, 32311, 32318, 32330, 32331, 32333, 32334, 32351, 32383, 32385), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints167
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (32214, true, 977158, 3, 922437152),
   (32239, true, 54289, 1, 10177440),
   (32262, false, 25538, 1, 3150440),
   (32270, true, 24597061958595025, 873054, 11872486866235301394425),
   (32294, true, 15565708, 11, 59445438852),
   (32311, true, 146389406524201, 20447, 1763630024973881772840),
   (32318, true, 319225, 2, 164911635),
   (32330, true, 394426, 3, 167236624),
   (32331, false, 736164, 5, 286334334),
   (32333, true, 94937500, 27, 896068353250),
   (32334, true, 5855650, 11, 10542766240),
   (32351, true, 135598488169, 675, 49636496304684928),
   (32383, true, 16278318823, 513, 1769527644992380),
   (32385, true, 3433609, 3, 6339513248)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints167

#print axioms CongruentPoints167.on_curve
#print axioms CongruentPoints167.indep
#print axioms CongruentPoints167.count
