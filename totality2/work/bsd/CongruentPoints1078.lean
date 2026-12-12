/-
  bsd/CongruentPoints1078.lean — T39 goal G893: points for congruent curves in 214401–214600 with Tunnell A = 2B
  (n = 214403, 214409, 214430, 214485, 214489, 214505, 214509, 214534, 214565, 214591), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1078
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (214403, false, 4900, 1, 15004290),
   (214409, true, 3997456104591405625, 4249724, 1984575006590936311547171475),
   (214430, true, 1367645, 1, 1579629975),
   (214485, true, 1497840, 1, 1814258700),
   (214489, true, 470492, 1, 287235366),
   (214505, true, 1643331144141897961, 1191630, 2070124043199822420780853459),
   (214509, false, 7198203, 7, 20549647404),
   (214534, true, 225388, 1, 32805612),
   (214565, true, 13305022236025, 7742, 12436968931466955525),
   (214591, true, 17790993, 4, 73630589703)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints1078

#print axioms CongruentPoints1078.on_curve
#print axioms CongruentPoints1078.indep
#print axioms CongruentPoints1078.count
