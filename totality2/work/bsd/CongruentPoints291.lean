/-
  bsd/CongruentPoints291.lean — T39 goal G364: points for congruent curves in 57001–57200 with Tunnell A = 2B
  (n = 57001, 57043, 57083, 57090, 57102, 57109, 57135, 57166, 57185, 57199), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints291
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (57001, true, 121801, 1, 37566360),
   (57043, true, 9264296587, 3, 891699810779960),
   (57083, true, 154617455196, 775, 59284223840776494),
   (57090, false, 756150, 53, 139447564200),
   (57102, false, 565494, 145, 902820218904),
   (57109, true, 325266851, 25, 5830811535276),
   (57135, true, 65559, 1, 8231652),
   (57166, true, 16177978, 11, 58823128008),
   (57185, true, 2247135912025, 4041, 3063929699383300900),
   (57199, true, 1808446696225, 4521, 1855436956209254080)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints291

#print axioms CongruentPoints291.on_curve
#print axioms CongruentPoints291.indep
#print axioms CongruentPoints291.count
