/-
  bsd/CongruentPoints415.lean — T39 goal G630: points for congruent curves in 81801–82000 with Tunnell A = 2B
  (n = 81814, 81842, 81851, 81926, 81934, 81941, 81959, 81978), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints415
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (81814, true, 821142, 1, 740390784),
   (81842, true, 29233600, 7, 156566258640),
   (81851, true, 116699, 1, 28415640),
   (81926, true, 24495874, 5, 120813650568),
   (81934, true, 92016, 1, 12703320),
   (81941, true, 100213843, 33, 456574268708),
   (81959, true, 133209, 1, 38326800),
   (81978, false, 61347, 1, 13468455)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints415

#print axioms CongruentPoints415.on_curve
#print axioms CongruentPoints415.indep
#print axioms CongruentPoints415.count
