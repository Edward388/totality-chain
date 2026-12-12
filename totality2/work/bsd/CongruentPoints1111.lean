/-
  bsd/CongruentPoints1111.lean — T39 goal G896: points for congruent curves in 221001–221200 with Tunnell A = 2B
  (n = 221018, 221046, 221091, 221141, 221154, 221182, 221189, 221190), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1111
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (221018, false, 216482, 1, 20727000),
   (221046, false, 67431, 8, 3673563075),
   (221091, false, 98397, 1, 62105472),
   (221141, false, 5370212, 39, 779361303518),
   (221154, false, 32798, 1, 39608576),
   (221182, true, 42943185141025, 13818, 51008073097803408145),
   (221189, false, 567333, 19, 60142127604),
   (221190, false, 2304, 1, 10616544)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints1111

#print axioms CongruentPoints1111.on_curve
#print axioms CongruentPoints1111.indep
#print axioms CongruentPoints1111.count
