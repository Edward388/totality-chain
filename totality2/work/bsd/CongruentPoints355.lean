/-
  bsd/CongruentPoints355.lean — T39 goal G492: points for congruent curves in 69801–70000 with Tunnell A = 2B
  (n = 69802, 69845, 69846, 69851, 69870, 69886, 69889, 69890, 69895, 69933, 69958, 69969, 69974, 69989, 69990), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints355
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (69802, true, 1280566225, 106, 36224793033735),
   (69845, true, 13265948640025, 13676, 8412805982664627075),
   (69846, false, 5046, 1, 4948560),
   (69851, false, 2304324, 101, 1081645321350),
   (69870, false, 14400, 1, 8204400),
   (69886, false, 97808404, 731, 369327404850300),
   (69889, true, 37061568, 17, 189173970888),
   (69890, true, 33171481, 18, 139609822429),
   (69895, true, 3988009, 3, 7864353748),
   (69933, false, 20667, 7, 492616620),
   (69958, false, 2062982, 23, 53071938480),
   (69969, true, 6615681, 7, 14552874720),
   (69974, true, 104076, 1, 24854340),
   (69989, true, 259050411, 7, 4169062135680),
   (69990, false, 1296, 1, 2519208)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints355

#print axioms CongruentPoints355.on_curve
#print axioms CongruentPoints355.indep
#print axioms CongruentPoints355.count
