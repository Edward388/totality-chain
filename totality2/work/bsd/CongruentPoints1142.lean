/-
  bsd/CongruentPoints1142.lean — T39 goal G899: points for congruent curves in 227201–227400 with Tunnell A = 2B
  (n = 227245, 227297, 227329, 227353, 227362, 227370, 227386, 227389, 227398), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1142
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (227245, false, 10210205, 7, 14196829200),
   (227297, true, 99960307225, 279, 31104948139798940),
   (227329, true, 29625742609, 80, 5093068671873273),
   (227353, true, 399847, 1, 207987360),
   (227362, false, 2792306111, 180, 360215267888287),
   (227370, false, 66927234, 35, 2211853499064),
   (227386, true, 18597862, 1, 80197728624),
   (227389, true, 55602768544526449, 423990, 8887986013426238487007457),
   (227398, true, 5394914033, 152, 90036954803145)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints1142

#print axioms CongruentPoints1142.on_curve
#print axioms CongruentPoints1142.indep
#print axioms CongruentPoints1142.count
