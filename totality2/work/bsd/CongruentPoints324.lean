/-
  bsd/CongruentPoints324.lean — T39 goal G406: points for congruent curves in 63601–63800 with Tunnell A = 2B
  (n = 63614, 63619, 63626, 63627, 63655, 63674, 63687, 63726, 63745, 63785, 63789), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints324
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (63614, true, 269314, 1, 135806880),
   (63619, true, 164879184999841, 8792, 2116194049319722606065),
   (63626, true, 1203409, 4, 703994265),
   (63627, true, 853948, 1, 786933910),
   (63655, true, 75212774695, 209, 20612963873619000),
   (63674, true, 67518, 1, 5835192),
   (63687, false, 8812703, 16, 40720169105),
   (63726, true, 1153776, 1, 1237424760),
   (63745, true, 103455, 1, 26208600),
   (63785, true, 157895434266025, 12488, 1980116801476468437525),
   (63789, true, 11209467, 1, 37529295516)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints324

#print axioms CongruentPoints324.on_curve
#print axioms CongruentPoints324.indep
#print axioms CongruentPoints324.count
