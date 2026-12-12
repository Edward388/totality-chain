/-
  bsd/CongruentPoints902.lean — T39 goal G875: points for congruent curves in 179201–179400 with Tunnell A = 2B
  (n = 179207, 179214, 179218, 179249, 179265, 179270, 179333, 179354, 179366, 179374, 179386, 179398), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints902
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (179207, true, 536798158899025, 13509, 12413922418679046978320),
   (179214, true, 35863884, 13, 115023445740),
   (179218, true, 1342553, 2, 1315270845),
   (179249, true, 1613227225, 46, 62978931388395),
   (179265, true, 1221025, 2, 1092065975),
   (179270, false, 1492273055, 634, 2783025177066225),
   (179333, false, 118586237, 367, 263029374498660),
   (179354, true, 155230174, 15, 1867537803032),
   (179366, false, 5838863, 12, 60796161719),
   (179374, false, 21007627475, 757, 14583941715226785),
   (179386, true, 235684033729, 1144, 10073065108470495),
   (179398, false, 8501702, 7, 6515934480)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints902

#print axioms CongruentPoints902.on_curve
#print axioms CongruentPoints902.indep
#print axioms CongruentPoints902.count
