/-
  bsd/CongruentPoints593.lean — T39 goal G797: points for congruent curves in 117401–117600 with Tunnell A = 2B
  (n = 117409, 117518, 117521, 117530, 117534, 117546), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints593
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (117409, true, 8001123601, 217, 517350625126320),
   (117518, false, 199829443, 449, 334897082283225),
   (117521, true, 856908529, 49, 23685339316080),
   (117530, true, 1609650, 1, 2036743800),
   (117534, false, 13310811, 11, 18269923005),
   (117546, true, 412918, 1, 254357488)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints593

#print axioms CongruentPoints593.on_curve
#print axioms CongruentPoints593.indep
#print axioms CongruentPoints593.count
