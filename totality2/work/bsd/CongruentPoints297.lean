/-
  bsd/CongruentPoints297.lean — T39 goal G371: points for congruent curves in 58201–58400 with Tunnell A = 2B
  (n = 58206, 58242, 58245, 58254, 58255, 58286, 58290, 58295, 58297, 58301, 58326, 58331, 58355, 58361, 58377), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints297
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (58206, true, 15541002, 13, 47431138104),
   (58242, false, 5105168, 11, 10976763320),
   (58245, true, 2128357020, 187, 28494084581550),
   (58254, true, 58482, 1, 1247616),
   (58255, true, 748225, 2, 615027975),
   (58286, true, 46679536, 7, 318328409160),
   (58290, true, 610566, 1, 474909336),
   (58295, true, 6858348455, 181, 545509836881100),
   (58297, false, 831744, 5, 1091466096),
   (58301, true, 2161836448775809, 76272, 99271070322458370610625),
   (58326, false, 57600, 1, 2201760),
   (58331, true, 226310539, 41, 3068374829520),
   (58355, false, 17424, 1, 7351476),
   (58361, false, 45968, 1, 7709364),
   (58377, true, 18622263, 13, 68157482580)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints297

#print axioms CongruentPoints297.on_curve
#print axioms CongruentPoints297.indep
#print axioms CongruentPoints297.count
