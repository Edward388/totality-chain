/-
  bsd/CongruentPoints341.lean — T39 goal G449: points for congruent curves in 67001–67200 with Tunnell A = 2B
  (n = 67009, 67015, 67022, 67053, 67065, 67073, 67106, 67111, 67137, 67151, 67165, 67182, 67199), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints341
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (67009, false, 57600, 1, 8217840),
   (67015, true, 181251993169, 1639, 8967963791516028),
   (67022, true, 17530624, 15, 37430073568),
   (67053, true, 81651117, 17, 716727753720),
   (67065, true, 16600560, 7, 66298486500),
   (67073, false, 65025, 1, 4194240),
   (67106, true, 948562, 3, 712383056),
   (67111, false, 53361, 1, 9401700),
   (67137, true, 448063, 1, 296536240),
   (67151, true, 5865262225, 171, 423271401561980),
   (67165, true, 112651, 1, 30354324),
   (67182, false, 4107, 1, 4297365),
   (67199, true, 45626508224, 815, 2020471188466632)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints341

#print axioms CongruentPoints341.on_curve
#print axioms CongruentPoints341.indep
#print axioms CongruentPoints341.count
