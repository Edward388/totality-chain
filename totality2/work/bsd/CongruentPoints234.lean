/-
  bsd/CongruentPoints234.lean — T39 goal G304: points for congruent curves in 45601–45800 with Tunnell A = 2B
  (n = 45645, 45651, 45655, 45687, 45695, 45709, 45727, 45746, 45758, 45771, 45778, 45791, 45797), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints234
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (45645, true, 1006875, 1, 1009291500),
   (45651, false, 17424, 1, 5569740),
   (45655, true, 30089053651801, 18941, 138451680245877719124),
   (45687, false, 44100, 1, 2506770),
   (45695, true, 256880, 1, 128118900),
   (45709, true, 48588667, 17, 325932778236),
   (45727, true, 588761544119281, 58035, 13788519462169991186804),
   (45746, false, 42618896, 51, 725235036920),
   (45758, true, 22917497, 22, 28211214675),
   (45771, true, 53067, 1, 6186096),
   (45778, true, 142578, 1, 50986320),
   (45791, true, 332734081, 70, 4481774135271),
   (45797, false, 544644, 5, 743227254)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints234

#print axioms CongruentPoints234.on_curve
#print axioms CongruentPoints234.indep
#print axioms CongruentPoints234.count
