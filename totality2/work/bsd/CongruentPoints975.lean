/-
  bsd/CongruentPoints975.lean — T39 goal G882: points for congruent curves in 193801–194000 with Tunnell A = 2B
  (n = 193807, 193823, 193830, 193895, 193929, 193973, 193990), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints975
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (193807, true, 451295086225, 299, 302949745839087660),
   (193823, false, 15939567, 23, 404377413720),
   (193830, true, 191079105, 4, 2640964650975),
   (193895, true, 34873695025, 411, 2236420128597200),
   (193929, true, 32903287, 13, 16714869796),
   (193973, true, 163968025, 18, 1939259486645),
   (193990, true, 198063790, 29, 1580549044200)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints975

#print axioms CongruentPoints975.on_curve
#print axioms CongruentPoints975.indep
#print axioms CongruentPoints975.count
