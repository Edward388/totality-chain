/-
  bsd/CongruentPoints1038.lean — T39 goal G889: points for congruent curves in 206401–206600 with Tunnell A = 2B
  (n = 206409, 206427, 206445, 206465, 206466, 206482, 206510, 206555, 206565, 206571, 206591), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1038
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (206409, true, 698001766225, 106, 583152826599259505),
   (206427, false, 2701803, 19, 122409441180),
   (206445, false, 4805, 1, 14306500),
   (206465, true, 297500, 1, 116828250),
   (206466, false, 4335918350, 589, 4707848769142960),
   (206482, true, 4284850, 1, 8859283440),
   (206510, true, 199282150, 31, 255878280600),
   (206555, true, 10515477025, 22, 1078260858042825),
   (206565, true, 7986103225, 112, 675068316762925),
   (206571, true, 371918051921329, 24026, 6793863856899138506305),
   (206591, false, 27415087, 16, 236805800217)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints1038

#print axioms CongruentPoints1038.on_curve
#print axioms CongruentPoints1038.indep
#print axioms CongruentPoints1038.count
