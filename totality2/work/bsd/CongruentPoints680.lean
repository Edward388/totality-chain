/-
  bsd/CongruentPoints680.lean — T39 goal G839: points for congruent curves in 134801–135000 with Tunnell A = 2B
  (n = 134805, 134815, 134834, 134846, 134890, 134942, 134957, 134970, 134974, 134979, 134983, 134994), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints680
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (134805, true, 6739605, 1, 17493019200),
   (134815, true, 20460727681, 385, 628777903297704),
   (134834, false, 9197239022, 1647, 35065335782935088),
   (134846, true, 26943444414, 65, 4421631641532288),
   (134890, false, 6544810, 7, 2361956400),
   (134942, true, 751761882, 73, 6009083310120),
   (134957, false, 36974475, 17, 75480832980),
   (134970, false, 3750, 1, 8262000),
   (134974, true, 20988457, 4, 95644398549),
   (134979, false, 885573, 7, 6168026124),
   (134983, true, 95158059529, 250, 29238482446453917),
   (134994, true, 136806, 1, 8208360)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints680

#print axioms CongruentPoints680.on_curve
#print axioms CongruentPoints680.indep
#print axioms CongruentPoints680.count
