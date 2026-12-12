/-
  bsd/CongruentPoints481.lean — T39 goal G726: points for congruent curves in 95001–95200 with Tunnell A = 2B
  (n = 95034, 95035, 95046, 95062, 95090, 95095, 95186), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints481
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (95034, true, 260709, 1, 123958035),
   (95035, true, 230980761835, 101, 111009434144066100),
   (95046, true, 565068, 1, 418715388),
   (95062, true, 221830638121, 1230, 79546738993385419),
   (95090, true, 109971585, 34, 33907905375),
   (95095, true, 455455, 1, 300600300),
   (95186, false, 20193614, 15, 32059993616)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints481

#print axioms CongruentPoints481.on_curve
#print axioms CongruentPoints481.indep
#print axioms CongruentPoints481.count
