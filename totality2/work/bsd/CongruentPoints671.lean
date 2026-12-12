/-
  bsd/CongruentPoints671.lean — T39 goal G837: points for congruent curves in 133001–133200 with Tunnell A = 2B
  (n = 133023, 133055, 133081, 133114, 133115, 133139, 133161, 133185, 133198), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints671
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (133023, false, 45177, 1, 26593380),
   (133055, true, 5088205047025, 654, 11476771647873097825),
   (133081, true, 1509421102225, 3266, 630362285621998545),
   (133114, false, 1922, 1, 5835192),
   (133115, false, 5217871, 8, 15383359767),
   (133139, true, 2456292721, 50, 120613457139231),
   (133161, true, 1266993, 2, 1293989697),
   (133185, false, 65559, 1, 29683836),
   (133198, false, 318096, 5, 1869503208)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints671

#print axioms CongruentPoints671.on_curve
#print axioms CongruentPoints671.indep
#print axioms CongruentPoints671.count
