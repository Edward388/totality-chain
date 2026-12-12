/-
  bsd/CongruentPoints1183.lean — T39 goal G903: points for congruent curves in 235401–235600 with Tunnell A = 2B
  (n = 235410, 235451, 235505, 235590), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1183
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (235410, false, 178766, 1, 64760752),
   (235451, true, 2671857, 2, 4087050591),
   (235505, true, 8678089039, 13, 808409828764188),
   (235590, false, 112896, 1, 69477408)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 4 := rfl

end CongruentPoints1183

#print axioms CongruentPoints1183.on_curve
#print axioms CongruentPoints1183.indep
#print axioms CongruentPoints1183.count
