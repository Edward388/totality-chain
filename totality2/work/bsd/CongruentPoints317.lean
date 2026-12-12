/-
  bsd/CongruentPoints317.lean — T39 goal G392: points for congruent curves in 62201–62400 with Tunnell A = 2B
  (n = 62205, 62218, 62231, 62238, 62265, 62266, 62270, 62335, 62337, 62342, 62369, 62389, 62395), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints317
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (62205, true, 11400741, 13, 14895368136),
   (62218, true, 25374038680225, 712, 127815658204740796785),
   (62231, true, 5605894376329, 1146, 13271536518268194595),
   (62238, true, 68962, 1, 7799840),
   (62265, false, 15876, 1, 7586082),
   (62266, false, 222370031, 60, 421302178297),
   (62270, false, 93366650, 139, 11590246223400),
   (62335, true, 70785, 1, 8923200),
   (62337, true, 25781119225, 603, 1972436391854360),
   (62342, true, 15928381, 15, 30120568471),
   (62369, true, 20722112, 1, 94329831336),
   (62389, false, 1552516, 5, 186634602),
   (62395, true, 290405, 1, 152842200)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints317

#print axioms CongruentPoints317.on_curve
#print axioms CongruentPoints317.indep
#print axioms CongruentPoints317.count
