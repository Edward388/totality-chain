/-
  bsd/CongruentPoints505.lean — T39 goal G766: points for congruent curves in 99801–100000 with Tunnell A = 2B
  (n = 99807, 99829, 99834, 99885, 99889, 99905, 99910, 99957, 99977), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints505
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (99807, false, 1832015625, 151, 57783190459500),
   (99829, true, 187048649024329, 40530, 1230541863848653459517),
   (99834, true, 30559578, 17, 55679622768),
   (99885, true, 126960, 1, 27924300),
   (99889, false, 1729213223, 993, 4095184721379596),
   (99905, false, 30276, 1, 16566018),
   (99910, true, 12164094, 1, 42423354072),
   (99957, true, 42881553, 14, 249785046225),
   (99977, false, 4352, 1, 6589200)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints505

#print axioms CongruentPoints505.on_curve
#print axioms CongruentPoints505.indep
#print axioms CongruentPoints505.count
