/-
  bsd/CongruentPoints790.lean — T39 goal G855: points for congruent curves in 156801–157000 with Tunnell A = 2B
  (n = 156806, 156819, 156866, 156883, 156910, 156930, 156946, 156954, 156981), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints790
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (156806, true, 2176875649, 90, 82486104765857),
   (156819, false, 152100, 1, 14890590),
   (156866, false, 76176, 17, 12512241960),
   (156883, true, 18991100, 7, 75677634390),
   (156910, false, 7514, 31, 13071023784),
   (156930, false, 168111581591, 4646, 1387163672138886677),
   (156946, true, 169362, 1, 26194656),
   (156954, true, 214221, 1, 67479615),
   (156981, false, 133181796, 71, 9002162536290)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints790

#print axioms CongruentPoints790.on_curve
#print axioms CongruentPoints790.indep
#print axioms CongruentPoints790.count
