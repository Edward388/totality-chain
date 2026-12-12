/-
  bsd/CongruentPoints319.lean — T39 goal G395: points for congruent curves in 62601–62800 with Tunnell A = 2B
  (n = 62601, 62607, 62634, 62641, 62645, 62651, 62665, 62718, 62727, 62733, 62755, 62785, 62790), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints319
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (62601, true, 118754097, 29, 1159990019496),
   (62607, true, 258210350655625, 42757, 3719270030991056570800),
   (62634, true, 63948, 1, 3261348),
   (62641, true, 2866249, 6, 2995230205),
   (62645, false, 1139, 423, 378293614316),
   (62651, true, 20847132, 1, 95184780606),
   (62665, true, 1452025, 3, 1612314100),
   (62718, false, 7404123, 169, 4874148003555),
   (62727, true, 4244527, 1, 8743725620),
   (62733, true, 3172059, 5, 4910701752),
   (62755, true, 292259, 1, 154312752),
   (62785, true, 187489, 1, 76495512),
   (62790, true, 309465, 2, 100576125)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints319

#print axioms CongruentPoints319.on_curve
#print axioms CongruentPoints319.indep
#print axioms CongruentPoints319.count
