/-
  bsd/CongruentPoints833.lean — T39 goal G859: points for congruent curves in 165401–165600 with Tunnell A = 2B
  (n = 165410, 165423, 165445, 165461, 165487, 165495, 165557, 165570, 165581, 165594, 165599), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints833
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (165410, true, 1642285, 1, 2093913375),
   (165423, true, 246225, 1, 90498240),
   (165445, false, 508805, 3, 998182900),
   (165461, true, 37908479401, 304, 6753713440068075),
   (165487, true, 180625, 1, 30763200),
   (165495, true, 191455, 1, 42120100),
   (165557, false, 13285508, 9, 6647890150),
   (165570, true, 167445, 1, 10225125),
   (165581, false, 304317, 7, 4472640432),
   (165594, true, 446988, 1, 277579548),
   (165599, true, 30965088961, 431, 623292784295040)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints833

#print axioms CongruentPoints833.on_curve
#print axioms CongruentPoints833.indep
#print axioms CongruentPoints833.count
