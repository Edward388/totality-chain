/-
  bsd/CongruentPoints1088.lean — T39 goal G894: points for congruent curves in 216401–216600 with Tunnell A = 2B
  (n = 216403, 216455, 216465, 216481, 216510, 216515, 216521, 216529, 216535, 216543, 216591, 216597), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1088
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (216403, false, 107421875, 5569, 69560721361725000),
   (216455, true, 10149555025, 158, 865555884579825),
   (216465, true, 4736880625, 117, 254350483511500),
   (216481, true, 11500066965007768225, 2201832, 38835994699984874064914289295),
   (216510, true, 346560, 1, 159303600),
   (216515, true, 1482065, 2, 1464152625),
   (216521, false, 152561, 3, 758803400),
   (216529, false, 47, 1, 1484448),
   (216535, true, 2226544, 3, 1606841972),
   (216543, true, 118359417, 16, 1137702996045),
   (216591, false, 2974302948, 251, 726290596587114),
   (216597, true, 342439857, 38, 2580284322495)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints1088

#print axioms CongruentPoints1088.on_curve
#print axioms CongruentPoints1088.indep
#print axioms CongruentPoints1088.count
