/-
  bsd/CongruentPoints892.lean — T39 goal G874: points for congruent curves in 177201–177400 with Tunnell A = 2B
  (n = 177254, 177270, 177313, 177315, 177338, 177339, 177359, 177366, 177385), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints892
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (177254, true, 425062, 1, 251881344),
   (177270, true, 403056, 1, 229809096),
   (177313, true, 1016719305625, 2379, 164606858650028800),
   (177315, true, 5423016015169, 5518, 1188569274516608903),
   (177338, false, 118932212, 207, 82858877220700),
   (177339, false, 11664, 1, 19111140),
   (177359, false, 11025, 1, 18586680),
   (177366, false, 155316, 1, 33754140),
   (177385, true, 12074465, 2, 41884245975)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints892

#print axioms CongruentPoints892.on_curve
#print axioms CongruentPoints892.indep
#print axioms CongruentPoints892.count
