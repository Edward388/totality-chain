/-
  bsd/CongruentPoints827.lean — T39 goal G859: points for congruent curves in 164201–164400 with Tunnell A = 2B
  (n = 164215, 164226, 164262, 164263, 164265, 164289, 164359, 164373, 164383, 164390, 164397), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints827
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (164215, true, 2702440225, 39, 139885033944700),
   (164226, true, 726919018, 61, 10614263809688),
   (164262, true, 188538, 1, 40183920),
   (164263, true, 808929354025, 392, 727200827622346155),
   (164265, true, 9576015, 7, 16053907500),
   (164289, false, 4761, 1, 11331180),
   (164359, true, 8813642161, 110, 806093919011841),
   (164373, false, 108900, 1, 40630590),
   (164383, true, 180225, 1, 31367160),
   (164390, true, 79482565, 21, 290508775075),
   (164397, false, 34347, 1, 29795220)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints827

#print axioms CongruentPoints827.on_curve
#print axioms CongruentPoints827.indep
#print axioms CongruentPoints827.count
