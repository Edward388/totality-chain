/-
  bsd/CongruentPoints930.lean — T39 goal G878: points for congruent curves in 184801–185000 with Tunnell A = 2B
  (n = 184801, 184811, 184827, 184830, 184853, 184861, 184943, 184946, 184951, 184965, 184966, 184970), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints930
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (184801, true, 1797135968329, 2130, 2130939125148228733),
   (184811, false, 156816, 5, 1828574748),
   (184827, false, 176400, 1, 23172660),
   (184830, true, 1507005, 1, 1836034425),
   (184853, false, 3332322959, 240, 583765308062839),
   (184861, true, 13520473052549761, 207870, 1268426423070272366866009),
   (184943, true, 1088153, 2, 832437045),
   (184946, true, 17661457206, 67, 2344549659258840),
   (184951, true, 2527646453763602161, 3069, 4018597340741826318478853720),
   (184965, false, 1132365135, 112, 68146327326825),
   (184966, false, 14485266484, 343, 1954499677836420),
   (184970, true, 320650, 1, 148315200)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints930

#print axioms CongruentPoints930.on_curve
#print axioms CongruentPoints930.indep
#print axioms CongruentPoints930.count
