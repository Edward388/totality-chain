/-
  bsd/CongruentPoints360.lean — T39 goal G508: points for congruent curves in 70801–71000 with Tunnell A = 2B
  (n = 70822, 70882, 70935, 70941, 70959, 70966, 70967, 70998), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints360
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (70822, false, 28322, 1, 10924200),
   (70882, true, 797132, 1, 708878100),
   (70935, true, 62818905769, 708, 12979762021490453),
   (70941, true, 284089, 2, 7240805),
   (70959, true, 297025, 2, 47702215),
   (70966, false, 272441351, 270, 85272957513107),
   (70967, true, 1507456006225, 3426, 1542607576082729585),
   (70998, false, 43923, 1, 11690415)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints360

#print axioms CongruentPoints360.on_curve
#print axioms CongruentPoints360.indep
#print axioms CongruentPoints360.count
