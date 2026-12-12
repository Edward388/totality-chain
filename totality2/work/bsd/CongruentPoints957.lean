/-
  bsd/CongruentPoints957.lean — T39 goal G881: points for congruent curves in 190201–190400 with Tunnell A = 2B
  (n = 190205, 190210, 190211, 190221, 190230, 190273, 190293, 190311, 190335, 190385, 190390), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints957
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (190205, true, 635950426225, 1096, 473287968302409225),
   (190210, false, 6839290, 139, 9610980665400),
   (190211, true, 482589, 1, 308108760),
   (190221, true, 93018069, 17, 723680576820),
   (190230, false, 23717597396, 359, 956327104453292),
   (190273, true, 86872147222629639025, 12991716, 752333413836229324336754372105),
   (190293, false, 6274052, 31, 457788109850),
   (190311, false, 1570599, 5, 5628358476),
   (190335, true, 1470339025, 83, 25510369429900),
   (190385, true, 255025, 1, 85688400),
   (190390, true, 436810, 1, 259828800)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints957

#print axioms CongruentPoints957.on_curve
#print axioms CongruentPoints957.indep
#print axioms CongruentPoints957.count
