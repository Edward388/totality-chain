/-
  bsd/CongruentPoints555.lean — T39 goal G781: points for congruent curves in 109801–110000 with Tunnell A = 2B
  (n = 109830, 109855, 109886, 109889, 109921, 109934, 109939, 109945, 109970, 109973), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints555
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (109830, true, 34464654, 5, 201687155208),
   (109855, true, 1994433873037225, 54131, 87901867701151270433400),
   (109886, true, 107448768, 31, 205697732688),
   (109889, false, 2311175711, 401, 842194724127120),
   (109921, false, 56129, 1, 22390920),
   (109934, false, 3866918, 27, 157411297736),
   (109939, true, 259041020275, 643, 129796130458098060),
   (109945, true, 277255, 1, 134019600),
   (109970, true, 541205, 1, 389840325),
   (109973, true, 1208605225, 104, 7447547734485)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints555

#print axioms CongruentPoints555.on_curve
#print axioms CongruentPoints555.indep
#print axioms CongruentPoints555.count
