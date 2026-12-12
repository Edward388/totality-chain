/-
  bsd/CongruentPoints703.lean — T39 goal G841: points for congruent curves in 139401–139600 with Tunnell A = 2B
  (n = 139426, 139449, 139462, 139465, 139485, 139535, 139539, 139549, 139551, 139555, 139557, 139570), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints703
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (139426, true, 176418, 1, 45400608),
   (139449, true, 457263, 1, 294477372),
   (139462, false, 101563047, 38, 1752506173635),
   (139465, true, 159588265225, 507, 62123757198015700),
   (139485, true, 1535464225, 74, 52194502484425),
   (139535, true, 362232860, 47, 3621423017850),
   (139539, true, 11209633, 4, 36778805873),
   (139549, true, 7774517, 7, 10315221036),
   (139551, true, 199615983216, 653, 85130359380979380),
   (139555, true, 2157961, 2, 3062146659),
   (139557, true, 3611619, 5, 1773815472),
   (139570, false, 306, 1, 2441472)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints703

#print axioms CongruentPoints703.on_curve
#print axioms CongruentPoints703.indep
#print axioms CongruentPoints703.count
