/-
  bsd/CongruentPoints195.lean — T39 goal G260: points for congruent curves in 37801–38000 with Tunnell A = 2B
  (n = 37815, 37819, 37830, 37862, 37865, 37869, 37887, 37895, 37910, 37914, 37945, 37966, 37983), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints195
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (37815, false, 75615, 2, 36023625),
   (37819, true, 58176891, 31, 346492891920),
   (37830, true, 7376850, 1, 20035524600),
   (37862, true, 69938, 1, 15550920),
   (37865, true, 1631185883854981129, 5922443, 1209512649251471221479467892),
   (37869, true, 5294163121, 278, 320997080302145),
   (37887, true, 2184817, 3, 3189832820),
   (37895, true, 1452422677225, 2679, 1719446454536665400),
   (37910, false, 4189140, 127, 1251449908500),
   (37914, true, 142578, 1, 51898392),
   (37945, true, 10402721355625, 14268, 22472406234209331125),
   (37966, true, 89042, 1, 24033744),
   (37983, false, 1704733439, 280, 100811207698559)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints195

#print axioms CongruentPoints195.on_curve
#print axioms CongruentPoints195.indep
#print axioms CongruentPoints195.count
