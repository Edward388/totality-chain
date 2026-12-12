/-
  bsd/CongruentPoints277.lean — T39 goal G350: points for congruent curves in 54201–54400 with Tunnell A = 2B
  (n = 54202, 54210, 54215, 54222, 54230, 54237, 54285, 54291, 54294, 54301, 54359, 54366, 54383, 54385, 54395, 54397), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints277
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (54202, true, 110994674230801, 31550, 1021929139734948054951),
   (54210, false, 404010, 7, 1668742200),
   (54215, true, 2399401, 6, 2161860301),
   (54222, false, 51842, 19, 4456789120),
   (54230, true, 1286730, 1, 1458294000),
   (54237, true, 1548171, 5, 929701656),
   (54285, false, 222404, 1357, 47142307290806),
   (54291, true, 68403, 1, 10882872),
   (54294, true, 436361972929, 2610, 152960586520201217),
   (54301, false, 980100, 13, 9033137190),
   (54359, false, 36100, 1, 7721790),
   (54366, true, 3343509, 7, 3694577445),
   (54383, true, 2269566265201225, 120396, 101390631165262368450235),
   (54385, true, 10539280921, 58, 1081810088651019),
   (54395, true, 19932220, 19, 15269504250),
   (54397, true, 830053, 1, 754612740)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints277

#print axioms CongruentPoints277.on_curve
#print axioms CongruentPoints277.indep
#print axioms CongruentPoints277.count
