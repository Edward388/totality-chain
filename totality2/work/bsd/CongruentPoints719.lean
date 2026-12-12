/-
  bsd/CongruentPoints719.lean — T39 goal G843: points for congruent curves in 142601–142800 with Tunnell A = 2B
  (n = 142615, 142618, 142645, 142646, 142690, 142697, 142702, 142710, 142715, 142790), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints719
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (142615, true, 226261553412049, 30515, 2755557949928642341968),
   (142618, true, 1868125, 3, 1855197575),
   (142645, false, 218405, 7, 3264914400),
   (142646, true, 1666350, 1, 2143148280),
   (142690, true, 176890, 1, 43969800),
   (142697, true, 10703004270855625, 191464, 966022303972505663022075),
   (142702, false, 611618, 3, 883207360),
   (142710, true, 132871104, 23, 1260370419408),
   (142715, true, 157165, 1, 26096700),
   (142790, false, 1389779, 5, 3876309519)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints719

#print axioms CongruentPoints719.on_curve
#print axioms CongruentPoints719.indep
#print axioms CongruentPoints719.count
