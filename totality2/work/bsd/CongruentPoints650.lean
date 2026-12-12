/-
  bsd/CongruentPoints650.lean — T39 goal G835: points for congruent curves in 128801–129000 with Tunnell A = 2B
  (n = 128830, 128841, 128854, 128874, 128885, 128899, 128915, 128926, 128931, 128935, 128945, 128954, 128985), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints650
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (128830, false, 2928366351, 152, 28846226222793),
   (128841, false, 38913600, 37, 1073181459240),
   (128854, true, 54020758, 7, 394324919472),
   (128874, true, 2506188, 1, 3962283228),
   (128885, false, 81796, 1, 28486458),
   (128899, true, 401354883, 47, 5666783435592),
   (128915, true, 532475, 1, 376992300),
   (128926, false, 14537054, 23, 254060911440),
   (128931, false, 61347, 1, 28087488),
   (128935, true, 35352049, 12, 178872229943),
   (128945, true, 485809, 1, 326463648),
   (128954, true, 220158, 1, 83725272),
   (128985, false, 735, 2, 13987575)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints650

#print axioms CongruentPoints650.on_curve
#print axioms CongruentPoints650.indep
#print axioms CongruentPoints650.count
