/-
  bsd/CongruentPoints117.lean — T39 goal G176: points for congruent curves in 22201–22400 with Tunnell A = 2B
  (n = 22205, 22211, 22215, 22219, 22265, 22274, 22282, 22287, 22289, 22310, 22321, 22323, 22327, 22330, 22335, 22345, 22351, 22386), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints117
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (22205, false, 3232804, 13, 3426274194),
   (22211, true, 23275, 1, 1061340),
   (22215, true, 49350625, 1, 346688105500),
   (22219, false, 24531083, 943, 97860159811176),
   (22265, false, 3254416, 13, 3407281548),
   (22274, false, 6727, 2, 7286643),
   (22282, true, 19095674, 5, 83409904032),
   (22287, true, 3965913, 1, 7897832460),
   (22289, true, 725949444015601, 107953, 18264621012761794791120),
   (22310, true, 67476940, 41, 460789100100),
   (22321, true, 1723969, 8, 1267117215),
   (22323, false, 15123, 1, 2019240),
   (22327, true, 1809025, 9, 59336020),
   (22330, true, 1854405, 1, 2525081475),
   (22335, true, 270047554921, 268, 140330706357068981),
   (22345, true, 93025, 2, 7864425),
   (22351, false, 127991808, 109, 2632294689024),
   (22386, true, 70602, 1, 17791704)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 18 := rfl

end CongruentPoints117

#print axioms CongruentPoints117.on_curve
#print axioms CongruentPoints117.indep
#print axioms CongruentPoints117.count
