/-
  bsd/CongruentPoints212.lean — T39 goal G279: points for congruent curves in 41201–41400 with Tunnell A = 2B
  (n = 41205, 41210, 41230, 41255, 41290, 41309, 41314, 41354, 41359, 41361, 41374, 41385), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints212
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (41205, true, 202005, 1, 88882200),
   (41210, false, 6400, 1, 3256800),
   (41230, false, 6938420, 983, 104942318892300),
   (41255, true, 3651542338008049, 1255, 220655374805419085462532),
   (41290, true, 57589681690, 29, 13820283062414400),
   (41309, true, 152058429, 37, 1740562150620),
   (41314, false, 42350, 3, 76020560),
   (41354, false, 7187063, 54, 322706752901),
   (41359, true, 3093409098481, 7803, 3159870740212216940),
   (41361, false, 1862537, 11, 6339513248),
   (41374, true, 3040578, 7, 3951400032),
   (41385, true, 180625, 1, 74723500)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints212

#print axioms CongruentPoints212.on_curve
#print axioms CongruentPoints212.indep
#print axioms CongruentPoints212.count
