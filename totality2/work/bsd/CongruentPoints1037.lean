/-
  bsd/CongruentPoints1037.lean — T39 goal G889: points for congruent curves in 206201–206400 with Tunnell A = 2B
  (n = 206254, 206278, 206294, 206295, 206302, 206329, 206367), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1037
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (206254, false, 607887423, 56, 5448745306719),
   (206278, false, 578, 1, 4959240),
   (206294, false, 1077659, 5, 5235677139),
   (206295, true, 147356413512025, 12322, 1747889180365889539925),
   (206302, true, 315337858, 39, 554975676640),
   (206329, true, 891497, 2, 318264429),
   (206367, true, 607600, 1, 445461940)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints1037

#print axioms CongruentPoints1037.on_curve
#print axioms CongruentPoints1037.indep
#print axioms CongruentPoints1037.count
