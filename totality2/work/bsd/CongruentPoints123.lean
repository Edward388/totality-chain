/-
  bsd/CongruentPoints123.lean — T39 goal G182: points for congruent curves in 23401–23600 with Tunnell A = 2B
  (n = 23405, 23406, 23430, 23439, 23446, 23457, 23478, 23485, 23497, 23506, 23529, 23541, 23585, 23590), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints123
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (23405, true, 133225, 2, 34596525),
   (23406, false, 688127, 16, 4937629697),
   (23430, false, 9703398606, 1655, 6248966665636728),
   (23439, true, 72111, 1, 18312840),
   (23446, true, 380689, 4, 39972345),
   (23457, false, 86247, 2, 10850805),
   (23478, false, 163407482, 1013, 307968266402720),
   (23485, true, 361669, 3, 176494472),
   (23497, true, 3988987590025, 8136, 7336400354062311205),
   (23506, true, 1421298, 1, 1694214192),
   (23529, true, 7161372, 7, 18914377014),
   (23541, true, 23548, 1, 88102),
   (23585, false, 1782225, 389, 4764488628900),
   (23590, true, 409374, 1, 261491832)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints123

#print axioms CongruentPoints123.on_curve
#print axioms CongruentPoints123.indep
#print axioms CongruentPoints123.count
