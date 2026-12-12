/-
  bsd/CongruentPoints501.lean — T39 goal G760: points for congruent curves in 99001–99200 with Tunnell A = 2B
  (n = 99015, 99035, 99065, 99071, 99110, 99130, 99138, 99151, 99166, 99170, 99190), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints501
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (99015, true, 452025, 1, 296528400),
   (99035, true, 131151258632641, 34454, 665777837421636232761),
   (99065, true, 2275794216931225, 47307, 108051019485769565319700),
   (99071, true, 4951796161, 97, 342223227078720),
   (99110, false, 585322036, 127, 35988446953212),
   (99130, true, 162063934, 15, 2043511718248),
   (99138, false, 42608942, 21, 63924720560),
   (99151, true, 291350761, 6, 4972692908755),
   (99166, true, 8875357, 7, 22126265001),
   (99170, true, 99405, 1, 2153775),
   (99190, true, 212940, 1, 86950500)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints501

#print axioms CongruentPoints501.on_curve
#print axioms CongruentPoints501.indep
#print axioms CongruentPoints501.count
