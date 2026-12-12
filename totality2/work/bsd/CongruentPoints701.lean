/-
  bsd/CongruentPoints701.lean — T39 goal G841: points for congruent curves in 139001–139200 with Tunnell A = 2B
  (n = 139001, 139055, 139146, 139154, 139191), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints701
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (139001, false, 127449, 1, 19806360),
   (139055, true, 673208763049, 357, 552171644767851632),
   (139146, true, 147026922, 17, 1714791886416),
   (139154, true, 2879809, 2, 4794881985),
   (139191, true, 150187089, 2, 1840542775695)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 5 := rfl

end CongruentPoints701

#print axioms CongruentPoints701.on_curve
#print axioms CongruentPoints701.indep
#print axioms CongruentPoints701.count
