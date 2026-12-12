/-
  bsd/CongruentPoints951.lean — T39 goal G880: points for congruent curves in 189001–189200 with Tunnell A = 2B
  (n = 189010, 189031, 189051, 189065, 189085, 189095, 189105, 189137, 189145, 189174, 189191), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints951
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (189010, true, 10291041, 4, 31555679889),
   (189031, true, 1210459118472409, 76517, 17055692642960348846820),
   (189051, true, 345507, 1, 169989444),
   (189065, true, 7831615218254368489, 1655957, 21868716104533309382780577012),
   (189085, true, 2176785, 2, 3011516625),
   (189095, true, 121209895, 13, 1287249084900),
   (189105, true, 3243601, 4, 2105097049),
   (189137, true, 6461462861400625, 4256, 519393150010181641701975),
   (189145, true, 1801855, 3, 792816200),
   (189174, false, 3873024, 5, 5341384224),
   (189191, true, 199156825116, 343, 88320879878901930)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints951

#print axioms CongruentPoints951.on_curve
#print axioms CongruentPoints951.indep
#print axioms CongruentPoints951.count
