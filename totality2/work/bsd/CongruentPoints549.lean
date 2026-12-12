/-
  bsd/CongruentPoints549.lean — T39 goal G781: points for congruent curves in 108601–108800 with Tunnell A = 2B
  (n = 108615, 108619, 108647, 108654, 108655, 108669, 108699, 108717, 108721, 108766, 108790), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints549
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (108615, false, 3212391, 11, 22840838748),
   (108619, true, 177788, 1, 59347002),
   (108647, false, 3490259311, 215, 213343106373012),
   (108654, true, 20868757, 9, 86440812731),
   (108655, true, 151900, 1, 41371050),
   (108669, true, 135531, 1, 29816820),
   (108699, false, 1862341392, 131, 4595594224788),
   (108717, true, 141267, 1, 33904080),
   (108721, true, 5499783, 7, 3204540228),
   (108766, true, 417698, 1, 260643552),
   (108790, false, 97910054, 93, 9259860516544)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints549

#print axioms CongruentPoints549.on_curve
#print axioms CongruentPoints549.indep
#print axioms CongruentPoints549.count
