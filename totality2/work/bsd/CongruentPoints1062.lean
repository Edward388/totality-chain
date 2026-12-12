/-
  bsd/CongruentPoints1062.lean — T39 goal G891: points for congruent curves in 211201–211400 with Tunnell A = 2B
  (n = 211202, 211211, 211310, 211370, 211381, 211391), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1062
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (211202, false, 32400, 1, 37566360),
   (211211, true, 3428117, 1, 6335160216),
   (211310, true, 131329165, 21, 1060483007375),
   (211370, true, 198440734, 21, 2467815847048),
   (211381, true, 21845133, 7, 89895149532),
   (211391, true, 89468458150456225, 167841, 26701814971292849559007480)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints1062

#print axioms CongruentPoints1062.on_curve
#print axioms CongruentPoints1062.indep
#print axioms CongruentPoints1062.count
