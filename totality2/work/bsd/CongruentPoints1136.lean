/-
  bsd/CongruentPoints1136.lean — T39 goal G899: points for congruent curves in 226001–226200 with Tunnell A = 2B
  (n = 226005, 226051, 226055, 226066, 226077, 226114, 226119, 226159, 226185), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1136
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (226005, true, 390000, 1, 198490500),
   (226051, false, 2346687, 4, 4216015713),
   (226055, true, 5070505, 3, 10458255500),
   (226066, false, 191250, 1, 52713600),
   (226077, true, 531723, 1, 350937180),
   (226114, true, 272322, 1, 79196256),
   (226119, false, 198417, 1, 48306132),
   (226159, true, 48344209, 1, 336133607040),
   (226185, false, 27735, 1, 37384200)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints1136

#print axioms CongruentPoints1136.on_curve
#print axioms CongruentPoints1136.indep
#print axioms CongruentPoints1136.count
