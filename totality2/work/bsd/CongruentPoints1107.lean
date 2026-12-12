/-
  bsd/CongruentPoints1107.lean — T39 goal G896: points for congruent curves in 220201–220400 with Tunnell A = 2B
  (n = 220215, 220241, 220246, 220261, 220314, 220394), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1107
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (220215, true, 255025, 1, 64953100),
   (220241, true, 16956467089, 161, 2079115814238240),
   (220246, false, 3483, 1, 12996621),
   (220261, true, 5264518249, 54, 379124228009555),
   (220314, true, 316236, 1, 127576260),
   (220394, false, 31667567, 12, 11784806713)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints1107

#print axioms CongruentPoints1107.on_curve
#print axioms CongruentPoints1107.indep
#print axioms CongruentPoints1107.count
