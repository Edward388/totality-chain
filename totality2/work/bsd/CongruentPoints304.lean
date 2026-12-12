/-
  bsd/CongruentPoints304.lean — T39 goal G378: points for congruent curves in 59601–59800 with Tunnell A = 2B
  (n = 59630, 59631, 59645, 59655, 59662, 59665, 59685, 59690, 59709, 59710, 59714, 59730, 59735, 59754, 59766, 59789, 59795), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints304
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (59630, true, 152966169, 34, 1688892704547),
   (59631, true, 63063, 1, 5153148),
   (59645, true, 580444, 3, 168225778),
   (59655, true, 6936743055, 47, 577637037261900),
   (59662, true, 165187150, 49, 1057245180480),
   (59665, true, 13902761732860729, 270657, 1556157643675052046174908),
   (59685, true, 6327091459, 225, 442178355020948),
   (59690, false, 6871635, 23, 80788928625),
   (59709, true, 2041666619161, 514, 2917187060910496075),
   (59710, true, 544415244025, 1378, 392885936878547475),
   (59714, false, 24336, 1, 8506680),
   (59730, true, 99405, 1, 25052175),
   (59735, true, 358155625, 27, 6727807598500),
   (59754, true, 62658, 1, 4719528),
   (59766, false, 2669334, 7, 1968023520),
   (59789, true, 210279001, 4, 3049224239325),
   (59795, true, 27332355625, 382, 4282277712589875)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 17 := rfl

end CongruentPoints304

#print axioms CongruentPoints304.on_curve
#print axioms CongruentPoints304.indep
#print axioms CongruentPoints304.count
