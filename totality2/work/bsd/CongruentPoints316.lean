/-
  bsd/CongruentPoints316.lean — T39 goal G391: points for congruent curves in 62001–62200 with Tunnell A = 2B
  (n = 62062, 62090, 62094, 62095, 62101, 62123, 62130, 62139, 62146, 62185, 62186), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints316
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (62062, false, 12919312, 43, 409838169720),
   (62090, false, 29435, 3, 95739875),
   (62094, true, 74892, 1, 11458476),
   (62095, true, 82263518095, 1107, 8964786598905500),
   (62101, true, 20983457, 4, 96012574449),
   (62123, true, 16226938225, 456, 1251027872694665),
   (62130, true, 417453541, 1, 8529277002461),
   (62139, false, 336875, 3, 259097300),
   (62146, true, 66654, 1, 6221040),
   (62185, true, 3480304424751025, 221169, 99764994746350103354900),
   (62186, true, 62658, 1, 1921512)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints316

#print axioms CongruentPoints316.on_curve
#print axioms CongruentPoints316.indep
#print axioms CongruentPoints316.count
