/-
  bsd/CongruentPoints637.lean — T39 goal G831: points for congruent curves in 126201–126400 with Tunnell A = 2B
  (n = 126222, 126238, 126242, 126294, 126334, 126373, 126381), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints637
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (126222, true, 158922, 1, 38494440),
   (126238, false, 9465183, 22, 185705676975),
   (126242, false, 2421863, 6, 5984722205),
   (126294, false, 11094, 1, 13250880),
   (126334, false, 1135706, 3, 57926440),
   (126373, false, 8508253, 17, 103598970540),
   (126381, true, 2613765625, 92, 121925746997875)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints637

#print axioms CongruentPoints637.on_curve
#print axioms CongruentPoints637.indep
#print axioms CongruentPoints637.count
