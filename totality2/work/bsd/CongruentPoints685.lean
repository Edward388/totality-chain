/-
  bsd/CongruentPoints685.lean — T39 goal G839: points for congruent curves in 135801–136000 with Tunnell A = 2B
  (n = 135807, 135826, 135845, 135861, 135870, 135874, 135889, 135894, 135915, 135942), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints685
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (135807, true, 85617621852, 767, 9006165627299190),
   (135826, false, 2784546, 5, 3242917392),
   (135845, true, 26897989225, 168, 4366387220819275),
   (135861, false, 2783, 6, 258020279),
   (135870, true, 825846, 1, 740269656),
   (135874, false, 50176, 1, 28284480),
   (135889, true, 78018090856225, 22236, 350258861720558678095),
   (135894, false, 135168, 1, 5157504),
   (135915, false, 41616, 1, 26394948),
   (135942, false, 32258, 1, 23718520)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints685

#print axioms CongruentPoints685.on_curve
#print axioms CongruentPoints685.indep
#print axioms CongruentPoints685.count
