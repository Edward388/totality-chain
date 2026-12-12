/-
  bsd/CongruentPoints495.lean — T39 goal G751: points for congruent curves in 97801–98000 with Tunnell A = 2B
  (n = 97805, 97826, 97845, 97858, 97869, 97881, 97903, 97905, 97923, 97934, 97953, 97966), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints495
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (97805, true, 3256245, 1, 5873265300),
   (97826, true, 151618, 1, 45104592),
   (97845, false, 178695, 4, 657456525),
   (97858, true, 691879594849, 2650, 66765607625734257),
   (97869, true, 193819, 1, 73651220),
   (97881, true, 16716400, 13, 9849920660),
   (97903, true, 485537, 2, 200003895),
   (97905, true, 31427505, 17, 76683112200),
   (97923, false, 52983, 2, 89331165),
   (97934, true, 20834734, 1, 95099261040),
   (97953, true, 23337328, 1, 112738660300),
   (97966, true, 39333349, 19, 107970043005)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints495

#print axioms CongruentPoints495.on_curve
#print axioms CongruentPoints495.indep
#print axioms CongruentPoints495.count
