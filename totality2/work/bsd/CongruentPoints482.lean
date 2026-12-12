/-
  bsd/CongruentPoints482.lean — T39 goal G727: points for congruent curves in 95201–95400 with Tunnell A = 2B
  (n = 95205, 95214, 95230, 95243, 95263, 95266, 95270, 95285, 95345, 95357, 95381, 95394), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints482
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (95205, true, 2502819, 5, 1224523872),
   (95214, false, 2733122, 19, 56644820848),
   (95230, true, 133750, 1, 34347000),
   (95243, true, 1315739761249, 2970, 1161507459195409193),
   (95263, true, 448063, 1, 293065080),
   (95266, false, 93150, 1, 6094080),
   (95270, false, 19220, 1, 12936300),
   (95285, true, 1538604564025, 1554, 1887028892394269275),
   (95345, true, 40352485510050390625, 9425932, 250621464681386477569777940625),
   (95357, false, 1208821275, 191, 113411386041540),
   (95381, true, 5255132, 7, 5508092946),
   (95394, true, 9865297702, 69, 978823927717064)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints482

#print axioms CongruentPoints482.on_curve
#print axioms CongruentPoints482.indep
#print axioms CongruentPoints482.count
