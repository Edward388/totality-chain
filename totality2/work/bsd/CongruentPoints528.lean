/-
  bsd/CongruentPoints528.lean — T39 goal G779: points for congruent curves in 104401–104600 with Tunnell A = 2B
  (n = 104403, 104405, 104410, 104429, 104462, 104482, 104509, 104511, 104531, 104538, 104539, 104554, 104561, 104585, 104590), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints528
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (104403, true, 5123395314273569281, 3085800, 11376351594379774657134044929),
   (104405, true, 4961299, 1, 11048337132),
   (104410, true, 388090, 1, 232854000),
   (104429, true, 107161802501, 437, 34467221722542960),
   (104462, false, 70262, 1, 20490360),
   (104482, false, 21250, 1, 14912400),
   (104509, true, 326888461123249, 37290, 5293996681109043919807),
   (104511, true, 2718177, 1, 4478116104),
   (104531, true, 1246588, 3, 913161158),
   (104538, true, 720762, 1, 605440080),
   (104539, true, 26030315539, 285, 3969982640608712),
   (104554, true, 580842, 1, 435446304),
   (104561, false, 53361, 1, 20771520),
   (104585, false, 74529, 1, 20030556),
   (104590, false, 13248010, 19, 128689857000)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints528

#print axioms CongruentPoints528.on_curve
#print axioms CongruentPoints528.indep
#print axioms CongruentPoints528.count
