/-
  bsd/CongruentPoints973.lean — T39 goal G882: points for congruent curves in 193401–193600 with Tunnell A = 2B
  (n = 193466, 193474, 193477, 193490, 193494, 193551, 193578, 193582, 193595), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints973
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (193466, true, 866502, 1, 786231264),
   (193474, false, 42929378, 17, 234728313456),
   (193477, false, 7559544725, 1913, 61557695186780520),
   (193490, false, 57732914719, 1808, 151338812995556271),
   (193494, false, 185556, 1, 23628780),
   (193551, true, 285254689596, 373, 151671982677672690),
   (193578, true, 867328, 1, 787371200),
   (193582, false, 56003031, 50, 3597354880203),
   (193595, false, 188356, 1, 19414122)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints973

#print axioms CongruentPoints973.on_curve
#print axioms CongruentPoints973.indep
#print axioms CongruentPoints973.count
