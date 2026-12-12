/-
  bsd/CongruentPoints1113.lean — T39 goal G896: points for congruent curves in 221401–221600 with Tunnell A = 2B
  (n = 221415, 221455, 221465, 221482, 221533, 221543, 221593), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1113
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (221415, true, 13341364598280625, 96999, 1522089239459860808886500),
   (221455, true, 29684114545969, 8261, 139198141843535340228),
   (221465, false, 207025, 1, 35790300),
   (221482, true, 93360321, 20, 284581870881),
   (221533, true, 354580386393025, 38442, 2564688790947341735495),
   (221543, false, 78400, 1, 58017960),
   (221593, false, 2039184, 5, 7355432364)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints1113

#print axioms CongruentPoints1113.on_curve
#print axioms CongruentPoints1113.indep
#print axioms CongruentPoints1113.count
