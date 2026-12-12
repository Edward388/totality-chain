/-
  bsd/CongruentPoints242.lean — T39 goal G312: points for congruent curves in 47201–47400 with Tunnell A = 2B
  (n = 47229, 47233, 47235, 47242, 47249, 47273, 47294, 47299, 47310, 47321, 47329, 47355, 47362, 47377, 47382, 47390), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints242
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (47229, false, 190798608, 379, 93670521860916),
   (47233, true, 163231627273, 591, 65611041266590820),
   (47235, false, 19459815, 46, 432471494475),
   (47242, false, 4839686150, 387, 359057343310640),
   (47249, true, 130479560245225, 52089, 277441595587665931420),
   (47273, true, 1329409, 5, 701927952),
   (47294, false, 419354, 3, 47218600),
   (47299, false, 15876, 1, 5613930),
   (47310, true, 904008885, 47, 26998362398475),
   (47321, true, 1119638521, 1, 37464224517720),
   (47329, true, 60912, 1, 9463356),
   (47355, true, 1166445, 1, 1258746300),
   (47362, false, 98192, 79, 92623725480),
   (47377, true, 30747673, 24, 78560304515),
   (47382, true, 58073620566025, 25066, 379982777905959437755),
   (47390, true, 42636055225, 918, 3082745454809075)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints242

#print axioms CongruentPoints242.on_curve
#print axioms CongruentPoints242.indep
#print axioms CongruentPoints242.count
