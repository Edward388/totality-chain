/-
  bsd/CongruentPoints937.lean — T39 goal G879: points for congruent curves in 186201–186400 with Tunnell A = 2B
  (n = 186230, 186277, 186295, 186321, 186337, 186361), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints937
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (186230, true, 2112880, 3, 1870006600),
   (186277, true, 116050571, 5, 1249168346244),
   (186295, true, 3845521, 4, 4764600519),
   (186321, false, 5609375, 8, 24922363375),
   (186337, true, 13140625, 7, 34257642000),
   (186361, true, 2785561, 1, 4638685080)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints937

#print axioms CongruentPoints937.on_curve
#print axioms CongruentPoints937.indep
#print axioms CongruentPoints937.count
