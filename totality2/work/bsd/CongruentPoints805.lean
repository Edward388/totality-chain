/-
  bsd/CongruentPoints805.lean — T39 goal G856: points for congruent curves in 159801–160000 with Tunnell A = 2B
  (n = 159803, 159829, 159865, 159915, 159919, 159965, 159970, 159978, 159997, 159999), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints805
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (159803, true, 14085493, 9, 20846529640),
   (159829, true, 7359613, 1, 19960895892),
   (159865, true, 9824452859762805625, 618267, 30793152882923694620486816500),
   (159915, false, 2558535, 4, 37077075),
   (159919, true, 167281, 1, 20073720),
   (159965, false, 10609040, 9, 24229445500),
   (159970, false, 41616, 1, 31510248),
   (159978, false, 286286, 5, 2134444312),
   (159997, false, 3992004, 5, 502702794),
   (159999, true, 160801, 1, 6432040)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints805

#print axioms CongruentPoints805.on_curve
#print axioms CongruentPoints805.indep
#print axioms CongruentPoints805.count
