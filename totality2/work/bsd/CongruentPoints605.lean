/-
  bsd/CongruentPoints605.lean — T39 goal G806: points for congruent curves in 119801–120000 with Tunnell A = 2B
  (n = 119819, 119833, 119841, 119847, 119881, 119886, 119910, 119922, 119930, 119946, 119966, 119969, 119973), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints605
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (119819, true, 823013654401, 1798, 658774369456295385),
   (119833, true, 3008439, 5, 477338988),
   (119841, true, 863041, 1, 793997720),
   (119847, true, 52612833, 17, 287266068180),
   (119881, true, 753653427657001, 33720, 20348640970319848625749),
   (119886, true, 2362369, 2, 3555365345),
   (119910, false, 88935, 2, 140557725),
   (119922, true, 4530966, 5, 7231421736),
   (119930, true, 202005, 1, 73058475),
   (119946, true, 232854, 1, 96309360),
   (119966, true, 223573, 1, 89205627),
   (119969, false, 1071017, 3, 141596128),
   (119973, true, 141148, 1, 27936370)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints605

#print axioms CongruentPoints605.on_curve
#print axioms CongruentPoints605.indep
#print axioms CongruentPoints605.count
