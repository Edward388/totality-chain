/-
  bsd/CongruentPoints947.lean — T39 goal G880: points for congruent curves in 188201–188400 with Tunnell A = 2B
  (n = 188214, 188230, 188231, 188279, 188342, 188354, 188355, 188383), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints947
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (188214, false, 26896779582, 761, 17323243892668728),
   (188230, false, 1571150, 9, 19009226600),
   (188231, true, 107202249, 23, 411205816560),
   (188279, false, 74529, 1, 47201700),
   (188342, true, 191456650, 17, 2539829920320),
   (188354, true, 272322, 1, 102635136),
   (188355, false, 20880, 11, 3293271900),
   (188383, true, 30128137, 6, 161126586595)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints947

#print axioms CongruentPoints947.on_curve
#print axioms CongruentPoints947.indep
#print axioms CongruentPoints947.count
