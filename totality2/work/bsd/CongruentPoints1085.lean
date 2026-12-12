/-
  bsd/CongruentPoints1085.lean — T39 goal G893: points for congruent curves in 215801–216000 with Tunnell A = 2B
  (n = 215826, 215895, 215906, 215929, 215930, 215934, 215941, 215969, 215974), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1085
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (215826, false, 180115236350, 4117, 1550649604678975360),
   (215895, true, 3783025, 4, 2999938825),
   (215906, true, 130348713474, 535, 41435870418310368),
   (215929, true, 2795968, 3, 3361235752),
   (215930, true, 2964130, 3, 3853369000),
   (215934, false, 404931, 5, 3425518503),
   (215941, false, 21086307, 71, 4997704487028),
   (215969, true, 33491232439921, 7353, 181657597316088292840),
   (215974, false, 17424, 1, 28415640)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints1085

#print axioms CongruentPoints1085.on_curve
#print axioms CongruentPoints1085.indep
#print axioms CongruentPoints1085.count
