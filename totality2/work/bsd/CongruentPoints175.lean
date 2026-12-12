/-
  bsd/CongruentPoints175.lean — T39 goal G238: points for congruent curves in 33801–34000 with Tunnell A = 2B
  (n = 33838, 33839, 33846, 33870, 33878, 33899, 33901, 33915, 33917, 33935, 33990, 33994), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints175
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (33838, false, 8750, 1, 3057600),
   (33839, true, 5153851337928241, 57387, 369910177619040745263460),
   (33846, false, 3600, 1, 2019240),
   (33870, true, 1274641, 6, 419356889),
   (33878, true, 52650, 1, 9247680),
   (33899, true, 29134501, 7, 157001712120),
   (33901, true, 320572, 3, 55691146),
   (33915, true, 180625, 2, 50683375),
   (33917, true, 88830625, 18, 830797548425),
   (33935, true, 1807472931928225, 204258, 47768292522896867493175),
   (33990, true, 48510, 1, 7623000),
   (33994, false, 14982338, 219, 6310473641416)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints175

#print axioms CongruentPoints175.on_curve
#print axioms CongruentPoints175.indep
#print axioms CongruentPoints175.count
