/-
  bsd/CongruentPoints762.lean — T39 goal G847: points for congruent curves in 151201–151400 with Tunnell A = 2B
  (n = 151206, 151215, 151242, 151257, 151262, 151270, 151286, 151305, 151307, 151341, 151351, 151387), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints762
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (151206, true, 1450200477, 83, 38423264265639),
   (151215, false, 36015, 1, 27871200),
   (151242, false, 85683, 1, 36481185),
   (151257, true, 80065372, 23, 25420755610),
   (151262, false, 596250, 11, 14125337400),
   (151270, false, 20, 1, 676500),
   (151286, false, 138338, 3, 503800696),
   (151305, true, 172480, 1, 34388200),
   (151307, false, 116443178591, 3900, 784311595649058673),
   (151341, true, 32012205832489, 4910, 179942680322511100237),
   (151351, true, 218233994835025, 36367, 1284278877711581167260),
   (151387, true, 101010332, 17, 915024416670)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints762

#print axioms CongruentPoints762.on_curve
#print axioms CongruentPoints762.indep
#print axioms CongruentPoints762.count
