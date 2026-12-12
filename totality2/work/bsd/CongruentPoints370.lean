/-
  bsd/CongruentPoints370.lean — T39 goal G539: points for congruent curves in 72801–73000 with Tunnell A = 2B
  (n = 72802, 72835, 72854, 72857, 72862, 72870, 72885, 72890, 72898, 72910, 72926, 72930, 72969), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints370
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (72802, true, 11470409, 10, 30020296923),
   (72835, false, 33635, 1, 11848200),
   (72854, false, 12482, 3, 73241848),
   (72857, true, 1407725879949300025, 4393312, 77059536195781648393143405),
   (72862, true, 85840225, 26, 651357674865),
   (72870, true, 78750, 1, 8379000),
   (72885, true, 139240590000625, 36754, 1161815754382431918625),
   (72890, true, 1656490, 3, 1957670000),
   (72898, true, 733552, 1, 625160040),
   (72910, true, 259210, 1, 126642600),
   (72926, true, 18647378064121, 15990, 1071540853894477331),
   (72930, true, 1221025, 2, 1310159825),
   (72969, true, 609375, 1, 472270500)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints370

#print axioms CongruentPoints370.on_curve
#print axioms CongruentPoints370.indep
#print axioms CongruentPoints370.count
