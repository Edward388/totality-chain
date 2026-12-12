/-
  bsd/CongruentPoints452.lean — T39 goal G689: points for congruent curves in 89201–89400 with Tunnell A = 2B
  (n = 89238, 89239, 89265, 89267, 89279, 89281, 89282, 89286, 89291, 89295, 89349, 89369, 89386), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints452
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (89238, true, 11360748, 11, 11904440940),
   (89239, true, 100489, 1, 14645400),
   (89265, true, 4390215, 7, 790238700),
   (89267, true, 7031198991540025, 45292, 589381835747899108203795),
   (89279, true, 99937, 1, 14196456),
   (89281, false, 15646527, 1364, 657047491595937),
   (89282, true, 120281288608133041, 630630, 39856448219578791781398839),
   (89286, true, 786258, 1, 692674488),
   (89291, true, 467741, 1, 314012580),
   (89295, true, 33000946176025, 1953, 189568623694745498300),
   (89349, true, 474721, 2, 215281495),
   (89369, false, 6137, 1, 6984552),
   (89386, true, 629442, 1, 494321784)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints452

#print axioms CongruentPoints452.on_curve
#print axioms CongruentPoints452.indep
#print axioms CongruentPoints452.count
