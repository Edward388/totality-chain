/-
  bsd/CongruentPoints340.lean — T39 goal G446: points for congruent curves in 66801–67000 with Tunnell A = 2B
  (n = 66802, 66805, 66810, 66815, 66830, 66845, 66859, 66865, 66878, 66890, 66918, 66965, 66982, 66990, 66993, 66995), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints340
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (66802, false, 385832223, 76, 69298167855),
   (66805, true, 1671583225, 158, 4643717686725),
   (66810, false, 31147215, 128, 6106538921175),
   (66815, true, 27996129, 20, 44111761617),
   (66830, true, 132845, 1, 41846175),
   (66845, true, 53087326071025, 27482, 119610010644573489825),
   (66859, true, 19755931, 5, 87495612204),
   (66865, true, 616225, 3, 104106700),
   (66878, true, 157922, 1, 56851920),
   (66890, true, 106090, 1, 26821200),
   (66918, true, 15255720274, 425, 1149675580931768),
   (66965, true, 72275, 1, 7310100),
   (66982, true, 121985350, 7, 1346803572960),
   (66990, true, 129514, 1, 39890312),
   (66993, false, 4100273, 17, 38315036600),
   (66995, true, 3904375225, 178, 204760396645275)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints340

#print axioms CongruentPoints340.on_curve
#print axioms CongruentPoints340.indep
#print axioms CongruentPoints340.count
