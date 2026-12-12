/-
  bsd/CongruentPoints384.lean — T39 goal G582: points for congruent curves in 75601–75800 with Tunnell A = 2B
  (n = 75603, 75605, 75610, 75621, 75631, 75639, 75665, 75686, 75719, 75774, 75777, 75790), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints384
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (75603, true, 673728, 1, 549509400),
   (75605, true, 75645, 1, 676500),
   (75610, true, 82810, 1, 9718800),
   (75621, true, 228481756365769, 1906, 3453639310347079501565),
   (75631, true, 764842949809, 3094, 215651652672528255),
   (75639, true, 3764793, 7, 1282549248),
   (75665, false, 75625, 1, 676500),
   (75686, true, 69858178, 29, 240591565032),
   (75719, true, 84917419839, 313, 24650840583497940),
   (75774, false, 1861494, 5, 479282904),
   (75777, false, 1010025, 61, 283374230040),
   (75790, true, 204490, 1, 85885800)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints384

#print axioms CongruentPoints384.on_curve
#print axioms CongruentPoints384.indep
#print axioms CongruentPoints384.count
