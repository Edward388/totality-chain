/-
  bsd/CongruentPoints727.lean — T39 goal G844: points for congruent curves in 144201–144400 with Tunnell A = 2B
  (n = 144205, 144245, 144246, 144251, 144274, 144291, 144313, 144335, 144337, 144358, 144391, 144395), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints727
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (144205, true, 345845, 1, 184862700),
   (144245, true, 7423683864124878025, 2840282, 19976859572666894106085980675),
   (144246, false, 2485242, 37, 311284268352),
   (144251, true, 98155700090206201, 352576, 30234470175374566804488435),
   (144274, false, 55133438, 21, 235791974816),
   (144291, true, 166341, 1, 33754140),
   (144313, true, 104142025, 18, 949630265155),
   (144335, true, 167268730225, 507, 66706358084843300),
   (144337, false, 47, 12, 142491545),
   (144358, true, 1315442, 1, 1499603880),
   (144391, true, 284220543919, 129, 151519203653102740),
   (144395, false, 67514510239, 688, 2765867294209041)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints727

#print axioms CongruentPoints727.on_curve
#print axioms CongruentPoints727.indep
#print axioms CongruentPoints727.count
