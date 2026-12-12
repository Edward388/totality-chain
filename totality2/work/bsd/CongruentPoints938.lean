/-
  bsd/CongruentPoints938.lean — T39 goal G879: points for congruent curves in 186401–186600 with Tunnell A = 2B
  (n = 186429, 186438, 186446, 186465, 186474, 186485, 186501, 186537, 186558, 186590, 186594), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints938
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (186429, false, 9072363, 7, 3217156956),
   (186438, true, 277725, 1, 108479385),
   (186446, true, 7007515542, 107, 558726677814696),
   (186465, true, 86706225, 8, 799691513175),
   (186474, false, 481234228775, 5494, 3890278195756087555),
   (186485, false, 69764240, 29, 1173215998500),
   (186501, true, 59706963, 13, 391836895848),
   (186537, false, 889239, 5, 4316896116),
   (186558, true, 323733, 1, 150535845),
   (186590, true, 2672890, 1, 4359240600),
   (186594, false, 1839362, 17, 73093092688)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints938

#print axioms CongruentPoints938.on_curve
#print axioms CongruentPoints938.indep
#print axioms CongruentPoints938.count
