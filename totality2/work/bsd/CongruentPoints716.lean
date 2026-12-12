/-
  bsd/CongruentPoints716.lean — T39 goal G843: points for congruent curves in 142001–142200 with Tunnell A = 2B
  (n = 142009, 142018, 142030, 142069, 142071, 142085, 142086, 142087, 142105, 142121, 142134, 142135, 142147, 142158, 142166, 142194), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints716
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (142009, true, 325333369, 47, 1555312473000),
   (142018, false, 6315458, 41, 599737926480),
   (142030, true, 46121644987845025, 562664, 2203981016717880801500175),
   (142069, true, 147325553, 14, 1755973266207),
   (142071, true, 142129, 1, 1530620),
   (142085, false, 139876, 1, 9333918),
   (142086, false, 20403978, 13, 57186876096),
   (142087, true, 11716963230025, 518, 40107011400975005955),
   (142105, true, 19139980345, 74, 2645775547064475),
   (142121, true, 2022400, 3, 2227787360),
   (142134, false, 451584, 5, 2368489536),
   (142135, false, 1328319, 16, 41908547871),
   (142147, false, 1433427683, 5983, 192647590076622120),
   (142158, false, 142100, 1, 1530620),
   (142166, false, 152631252, 457, 366812510507052),
   (142194, true, 146250, 1, 13080600)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints716

#print axioms CongruentPoints716.on_curve
#print axioms CongruentPoints716.indep
#print axioms CongruentPoints716.count
