/-
  bsd/CongruentPoints336.lean — T39 goal G433: points for congruent curves in 66001–66200 with Tunnell A = 2B
  (n = 66011, 66027, 66038, 66045, 66057, 66133, 66154, 66155, 66165, 66178), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints336
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (66011, true, 3136444542001, 1228, 5551848169155057705),
   (66027, false, 57600, 1, 7746480),
   (66038, true, 401000650, 47, 7479844301280),
   (66045, false, 7056, 1, 5516028),
   (66057, true, 2087471137, 172, 33528262578895),
   (66133, true, 789976747575625, 57246, 21351593834533419134525),
   (66154, true, 13064833, 12, 32317590977),
   (66155, true, 125438413995, 67, 44426757199877100),
   (66165, false, 1716275, 37, 118644396200),
   (66178, false, 20396943, 88, 2312689219575)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints336

#print axioms CongruentPoints336.on_curve
#print axioms CongruentPoints336.indep
#print axioms CongruentPoints336.count
