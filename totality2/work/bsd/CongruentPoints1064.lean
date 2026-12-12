/-
  bsd/CongruentPoints1064.lean — T39 goal G891: points for congruent curves in 211601–211800 with Tunnell A = 2B
  (n = 211609, 211614, 211679, 211694, 211701, 211715, 211730, 211751, 211758), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1064
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (211609, true, 453221521, 41, 5979017778900),
   (211614, false, 24336, 1, 32792760),
   (211679, true, 9337163641, 185, 569182928594436),
   (211694, true, 225806, 1, 37338000),
   (211701, true, 907137, 2, 309828519),
   (211715, false, 203117715, 41, 4164955492200),
   (211730, true, 3147125580, 13, 176539965014100),
   (211751, true, 235225, 1, 49679520),
   (211758, false, 72500, 1, 53571700)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints1064

#print axioms CongruentPoints1064.on_curve
#print axioms CongruentPoints1064.indep
#print axioms CongruentPoints1064.count
