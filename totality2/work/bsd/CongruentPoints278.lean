/-
  bsd/CongruentPoints278.lean — T39 goal G351: points for congruent curves in 54401–54600 with Tunnell A = 2B
  (n = 54410, 54417, 54426, 54434, 54438, 54462, 54467, 54502, 54519, 54529, 54582), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints278
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (54410, false, 15210, 1, 6442800),
   (54417, true, 89733633, 32, 666272225025),
   (54426, true, 58482, 1, 5175144),
   (54434, false, 51842, 1, 3778992),
   (54438, false, 3362, 1, 3150440),
   (54462, true, 2449225, 4, 3582236485),
   (54467, true, 8686972, 3, 25562896730),
   (54502, false, 85210900, 127, 8076393310740),
   (54519, false, 260100, 13, 4697119890),
   (54529, true, 68479, 1, 10840080),
   (54582, false, 5011778, 11, 9629135720)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints278

#print axioms CongruentPoints278.on_curve
#print axioms CongruentPoints278.indep
#print axioms CongruentPoints278.count
