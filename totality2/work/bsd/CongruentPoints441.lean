/-
  bsd/CongruentPoints441.lean — T39 goal G665: points for congruent curves in 87001–87200 with Tunnell A = 2B
  (n = 87002, 87014, 87042, 87054, 87061, 87087, 87106, 87110, 87113, 87141), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints441
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (87002, true, 141996161, 40, 333947273409),
   (87014, true, 54470764, 25, 22714308588),
   (87042, true, 478242, 1, 325204560),
   (87054, false, 2603738975, 252, 248843609161615),
   (87061, true, 764725, 1, 664393080),
   (87087, true, 121419375, 31, 969334581600),
   (87106, true, 31820850, 19, 27497614320),
   (87110, false, 453871, 8, 3743434233),
   (87113, true, 324427072225, 1767, 100726880744754460),
   (87141, true, 31895784525, 419, 4998380906629440)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints441

#print axioms CongruentPoints441.on_curve
#print axioms CongruentPoints441.indep
#print axioms CongruentPoints441.count
