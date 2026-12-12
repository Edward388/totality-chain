/-
  bsd/CongruentPoints149.lean — T39 goal G210: points for congruent curves in 28601–28800 with Tunnell A = 2B
  (n = 28601, 28614, 28615, 28618, 28633, 28634, 28645, 28655, 28658, 28671, 28686, 28705, 28706, 28734, 28770, 28797), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints149
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (28601, true, 108097609, 54, 715011827075),
   (28614, true, 4788076, 3, 10461946060),
   (28615, true, 32505608474161, 31291, 93964115281157581416),
   (28618, true, 12357441, 20, 16363390239),
   (28633, true, 11761313, 8, 39842551665),
   (28634, true, 38642, 1, 5100744),
   (28645, false, 15876, 1, 3004218),
   (28655, true, 394129895817025, 88914, 6402889560266739978425),
   (28658, false, 10288400, 31, 81941477640),
   (28671, false, 9395652, 23, 36495373698),
   (28686, true, 28812, 1, 456876),
   (28705, true, 1730976025, 242, 17166754919925),
   (28706, true, 94302, 1, 27584544),
   (28734, false, 507, 1, 646893),
   (28770, false, 286286, 5, 353040688),
   (28797, false, 9588125, 19, 12439483300)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints149

#print axioms CongruentPoints149.on_curve
#print axioms CongruentPoints149.indep
#print axioms CongruentPoints149.count
