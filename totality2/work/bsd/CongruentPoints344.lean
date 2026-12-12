/-
  bsd/CongruentPoints344.lean — T39 goal G458: points for congruent curves in 67601–67800 with Tunnell A = 2B
  (n = 67606, 67609, 67646, 67649, 67659, 67667, 67683, 67691, 67705, 67710, 67711, 67719, 67721, 67730, 67731, 67735, 67746, 67762, 67774, 67782), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints344
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (67606, true, 629442, 1, 496493976),
   (67609, true, 772495092889, 2640, 538017815240718787),
   (67646, true, 69100389, 29, 326038668765),
   (67649, true, 25586543025, 494, 3126885200891265),
   (67659, true, 26770411, 15, 113934869216),
   (67667, true, 1300117, 1, 1480418940),
   (67683, true, 59493357, 23, 366479079120),
   (67691, false, 3541903, 8, 4694845449),
   (67705, true, 29847745225, 538, 3889527202878525),
   (67710, true, 149850, 1, 51748200),
   (67711, false, 226576, 5, 798510468),
   (67719, true, 25548637948184569, 614226, 7952703836428096999685),
   (67721, false, 15424, 25, 5256562824),
   (67730, false, 11008530, 31, 212846712000),
   (67731, false, 2326275, 121, 1512472754520),
   (67735, false, 147591, 25, 16263741048),
   (67746, false, 141204, 5, 634209156),
   (67762, true, 69938, 1, 4577760),
   (67774, true, 80752, 1, 12476184),
   (67782, false, 5887791, 100, 1644652641177)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 20 := rfl

end CongruentPoints344

#print axioms CongruentPoints344.on_curve
#print axioms CongruentPoints344.indep
#print axioms CongruentPoints344.count
