/-
  bsd/CongruentPoints844.lean — T39 goal G869: points for congruent curves in 167601–167800 with Tunnell A = 2B
  (n = 167610, 167671, 167674, 167685, 167739, 167754, 167765, 167790), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints844
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (167610, false, 28851446784, 793, 17219396625471936),
   (167671, true, 1980279, 1, 2776688880),
   (167674, true, 59629432508218225, 576212, 5216732938172288696685705),
   (167685, false, 14641725, 11, 53747580600),
   (167739, false, 7248579, 55, 1365971217156),
   (167754, true, 295650, 1, 132372360),
   (167765, false, 1684804, 17, 62894334294),
   (167790, true, 734349, 1, 612647343)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints844

#print axioms CongruentPoints844.on_curve
#print axioms CongruentPoints844.indep
#print axioms CongruentPoints844.count
