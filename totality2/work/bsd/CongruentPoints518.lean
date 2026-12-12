/-
  bsd/CongruentPoints518.lean — T39 goal G772: points for congruent curves in 102401–102600 with Tunnell A = 2B
  (n = 102422, 102449, 102466, 102486, 102490, 102585, 102589, 102590), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints518
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (102422, true, 242028, 1, 107881740),
   (102449, true, 44344744864225, 19684, 131638682958311985105),
   (102466, true, 9020557, 9, 10612192591),
   (102486, true, 46067457, 4, 312475560831),
   (102490, true, 1918225, 2, 2595358425),
   (102585, true, 954529, 3, 236723192),
   (102589, true, 4487742766040689, 161910, 240674497617953096249887),
   (102590, false, 65610, 1, 20201400)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints518

#print axioms CongruentPoints518.on_curve
#print axioms CongruentPoints518.indep
#print axioms CongruentPoints518.count
