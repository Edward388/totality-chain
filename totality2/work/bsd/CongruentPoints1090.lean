/-
  bsd/CongruentPoints1090.lean — T39 goal G894: points for congruent curves in 216801–217000 with Tunnell A = 2B
  (n = 216811, 216858, 216871, 216910, 216942, 216959, 216965, 216970), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1090
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (216811, false, 7785503, 12, 84361778479),
   (216858, true, 337842, 1, 150573960),
   (216871, true, 23785129, 7, 103778853480),
   (216910, true, 4316509, 3, 7998491177),
   (216942, true, 3442857, 2, 6181953525),
   (216959, true, 288762049, 31, 3394871056080),
   (216965, false, 18515, 1, 29414700),
   (216970, true, 44184966986862025, 202742, 9096616396742273807348325)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints1090

#print axioms CongruentPoints1090.on_curve
#print axioms CongruentPoints1090.indep
#print axioms CongruentPoints1090.count
