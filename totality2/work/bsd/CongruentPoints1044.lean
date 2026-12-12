/-
  bsd/CongruentPoints1044.lean — T39 goal G889: points for congruent curves in 207601–207800 with Tunnell A = 2B
  (n = 207610, 207669, 207690, 207694, 207718, 207746, 207761, 207779, 207785), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1044
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (207610, false, 14400, 1, 24853200),
   (207669, true, 2849308, 1, 4796810018),
   (207690, true, 360150, 1, 176576400),
   (207694, true, 229842, 1, 47194224),
   (207718, false, 748503, 2, 312047925),
   (207746, true, 221804, 1, 36597660),
   (207761, true, 1653316921, 58, 60923482889115),
   (207779, false, 5326607, 6, 12120183647),
   (207785, true, 2053489, 3, 1215665488)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints1044

#print axioms CongruentPoints1044.on_curve
#print axioms CongruentPoints1044.indep
#print axioms CongruentPoints1044.count
