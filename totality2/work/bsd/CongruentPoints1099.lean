/-
  bsd/CongruentPoints1099.lean — T39 goal G895: points for congruent curves in 218601–218800 with Tunnell A = 2B
  (n = 218634, 218685, 218694, 218762, 218770), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1099
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (218634, true, 390000, 1, 201684600),
   (218685, true, 572498115, 29, 12972054570300),
   (218694, true, 289338, 1, 101902752),
   (218762, true, 580515812442, 829, 427213937927976480),
   (218770, false, 3006, 5, 299862528)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 5 := rfl

end CongruentPoints1099

#print axioms CongruentPoints1099.on_curve
#print axioms CongruentPoints1099.indep
#print axioms CongruentPoints1099.count
