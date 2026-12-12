/-
  bsd/CongruentPoints365.lean — T39 goal G523: points for congruent curves in 71801–72000 with Tunnell A = 2B
  (n = 71806, 71810, 71831, 71862, 71890, 71911, 71929, 71953, 71997), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints365
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (71806, true, 1182722, 1, 1283873184),
   (71810, true, 33745690, 1, 196031781000),
   (71831, true, 48417039071, 497, 9912491766639540),
   (71862, true, 42252378, 13, 263058334560),
   (71890, true, 1221025, 4, 452712975),
   (71911, false, 15463, 1, 8732976),
   (71929, false, 451094927, 168, 42039892706057),
   (71953, true, 8195068, 9, 16492574350),
   (71997, false, 9507332, 13, 23413217030)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints365

#print axioms CongruentPoints365.on_curve
#print axioms CongruentPoints365.indep
#print axioms CongruentPoints365.count
