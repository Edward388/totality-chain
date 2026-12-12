/-
  bsd/CongruentPoints458.lean — T39 goal G700: points for congruent curves in 90401–90600 with Tunnell A = 2B
  (n = 90449, 90465, 90473, 90487, 90501, 90514, 90551, 90565, 90591, 90595, 90597), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints458
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (90449, true, 27552001, 7, 142737106800),
   (90465, true, 268468225, 53, 1418997036700),
   (90473, false, 81225, 1, 11356680),
   (90487, true, 43249441225, 529, 7291574009606040),
   (90501, true, 282747, 1, 142438176),
   (90514, true, 35735058, 7, 211968224112),
   (90551, true, 1597399, 1, 2015678280),
   (90565, true, 50046219, 23, 102361199928),
   (90591, true, 152536653428329, 10065, 1880502345434508381892),
   (90595, true, 262205, 1, 125995800),
   (90597, true, 1221025, 2, 1288439945)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints458

#print axioms CongruentPoints458.on_curve
#print axioms CongruentPoints458.indep
#print axioms CongruentPoints458.count
