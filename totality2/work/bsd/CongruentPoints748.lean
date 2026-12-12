/-
  bsd/CongruentPoints748.lean — T39 goal G846: points for congruent curves in 148401–148600 with Tunnell A = 2B
  (n = 148434, 148461, 148506, 148566), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints748
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (148434, false, 4774068, 7, 11989197324),
   (148461, false, 159570483, 37, 1590093664956),
   (148506, false, 267438, 71, 387143728344),
   (148566, true, 453750, 1, 288802800)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 4 := rfl

end CongruentPoints748

#print axioms CongruentPoints748.on_curve
#print axioms CongruentPoints748.indep
#print axioms CongruentPoints748.count
