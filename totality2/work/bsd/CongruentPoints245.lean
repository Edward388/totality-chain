/-
  bsd/CongruentPoints245.lean — T39 goal G315: points for congruent curves in 47801–48000 with Tunnell A = 2B
  (n = 47801, 47814, 47821, 47829, 47831, 47838, 47859, 47861, 47879, 47885, 47886, 47894, 47905, 47957, 47959, 47978, 47994), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints245
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (47801, true, 304410545443225, 42712, 5088569059082888246205),
   (47814, false, 7863483, 13, 5216986269),
   (47821, false, 213444, 5, 543458454),
   (47829, true, 116523, 1, 36270432),
   (47831, false, 22743, 1, 6345696),
   (47838, true, 188538, 1, 79185960),
   (47859, true, 207088, 1, 91688212),
   (47861, true, 18220156229, 67, 2459223211119180),
   (47879, true, 3751969, 6, 6455275255),
   (47885, true, 75120095824225, 7562, 650647072654112790825),
   (47886, false, 57199367, 786, 223742482718957),
   (47894, true, 45108350, 13, 298042905720),
   (47905, true, 48841, 1, 2103036),
   (47957, true, 612157, 1, 477482460),
   (47959, true, 48841, 1, 2042040),
   (47978, false, 74263, 2, 48224085),
   (47994, true, 8009868, 11, 15613095492)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 17 := rfl

end CongruentPoints245

#print axioms CongruentPoints245.on_curve
#print axioms CongruentPoints245.indep
#print axioms CongruentPoints245.count
