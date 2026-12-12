/-
  bsd/CongruentPoints563.lean — T39 goal G782: points for congruent curves in 111401–111600 with Tunnell A = 2B
  (n = 111423, 111430, 111435, 111453, 111495, 111505, 111521, 111530, 111531, 111538, 111570, 111577, 111595), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints563
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (111423, false, 108900, 1, 7780410),
   (111430, false, 20339, 1, 15624609),
   (111435, true, 273885, 1, 130934700),
   (111453, true, 1105347, 1, 1156189320),
   (111495, false, 27225, 1, 17839800),
   (111505, false, 97344, 1, 16967496),
   (111521, false, 74529, 1, 22648080),
   (111530, true, 26187244, 15, 38311937972),
   (111531, true, 2246553, 2, 3300186357),
   (111538, false, 274000599, 50, 856638772149),
   (111570, true, 346188270, 7, 6440422575600),
   (111577, true, 151201091173764025, 1151808, 11987495955451092780662995),
   (111595, false, 94864, 1, 18102084)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints563

#print axioms CongruentPoints563.on_curve
#print axioms CongruentPoints563.indep
#print axioms CongruentPoints563.count
