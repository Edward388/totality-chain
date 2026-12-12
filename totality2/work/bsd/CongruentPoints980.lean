/-
  bsd/CongruentPoints980.lean — T39 goal G883: points for congruent curves in 194801–195000 with Tunnell A = 2B
  (n = 194821, 194910, 194914, 194915, 194934, 194979, 194999), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints980
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (194821, true, 430023169, 20, 8769743015553),
   (194910, true, 26020485, 7, 123467201325),
   (194914, false, 157922, 1, 45400608),
   (194915, false, 176400, 1, 34824300),
   (194934, false, 151877754, 59, 8150392152000),
   (194979, true, 164042332, 29, 59137260686),
   (194999, true, 243049, 1, 71524440)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints980

#print axioms CongruentPoints980.on_curve
#print axioms CongruentPoints980.indep
#print axioms CongruentPoints980.count
