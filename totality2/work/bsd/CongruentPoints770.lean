/-
  bsd/CongruentPoints770.lean — T39 goal G848: points for congruent curves in 152801–153000 with Tunnell A = 2B
  (n = 152813, 152830, 152845, 152859, 152862, 152886, 152889, 152930, 152990, 152997), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints770
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (152813, true, 1991691480529, 3390, 1325995383166738417),
   (152830, false, 8113475, 77, 2580929278425),
   (152845, false, 10414019, 9, 21605418296),
   (152859, true, 16443261, 5, 64852221384),
   (152862, true, 106697676, 25, 490702611924),
   (152886, false, 2511414, 7, 11184980400),
   (152889, true, 284089, 1, 127621520),
   (152930, true, 77290289, 20, 415324631337),
   (152990, false, 15210, 1, 18774600),
   (152997, true, 1200276025, 86, 13867582495195)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints770

#print axioms CongruentPoints770.on_curve
#print axioms CongruentPoints770.indep
#print axioms CongruentPoints770.count
