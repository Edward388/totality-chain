/-
  bsd/CongruentPoints356.lean — T39 goal G496: points for congruent curves in 70001–70200 with Tunnell A = 2B
  (n = 70005, 70013, 70045, 70057, 70081, 70151, 70161, 70189, 70195), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints356
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (70005, false, 21645975, 82, 2187689397075),
   (70013, false, 8957, 17, 1914951480),
   (70045, true, 239628697203025, 10602, 3707436318879506762575),
   (70057, true, 235897690249, 1835, 30619483573068),
   (70081, true, 132278417401, 265, 48076483813015476),
   (70151, false, 1127844, 5, 1426284054),
   (70161, true, 19153953, 4, 83683620657),
   (70189, true, 638428, 3, 73856818),
   (70195, true, 71548225225, 682, 17029294605721725)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints356

#print axioms CongruentPoints356.on_curve
#print axioms CongruentPoints356.indep
#print axioms CongruentPoints356.count
