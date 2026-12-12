/-
  bsd/CongruentPoints225.lean — T39 goal G294: points for congruent curves in 43801–44000 with Tunnell A = 2B
  (n = 43815, 43818, 43841, 43870, 43882, 43885, 43890, 43934, 43935, 43945, 43955, 43957, 43958, 43961, 43966, 43969, 43989, 43990), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints225
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (43815, true, 2226178809, 62, 104735416931973),
   (43818, true, 53868, 1, 7272180),
   (43841, true, 83167, 1, 20381256),
   (43870, true, 485809, 2, 315747273),
   (43882, true, 7393420225, 236, 599983546657185),
   (43885, true, 124531875, 53, 197102665500),
   (43890, true, 45486, 1, 2547216),
   (43934, false, 6727798, 13, 8146791576),
   (43935, false, 13689, 1, 4884516),
   (43945, true, 2289169, 3, 3411427672),
   (43955, true, 180625, 2, 17588625),
   (43957, false, 36200228, 39, 338199350930),
   (43958, true, 11948702, 13, 32349681720),
   (43961, true, 30196398765625, 14168, 158689529675573062125),
   (43966, true, 427378, 3, 105571088),
   (43969, false, 247009, 17, 6314206080),
   (43989, true, 5000083, 1, 11180185588),
   (43990, true, 26733885025, 132, 4369326937982225)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 18 := rfl

end CongruentPoints225

#print axioms CongruentPoints225.on_curve
#print axioms CongruentPoints225.indep
#print axioms CongruentPoints225.count
