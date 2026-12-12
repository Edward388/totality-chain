/-
  bsd/CongruentPoints1006.lean — T39 goal G886: points for congruent curves in 200001–200200 with Tunnell A = 2B
  (n = 200010, 200022, 200033, 200046, 200078, 200123, 200130, 200166), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1006
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (200010, true, 4520226, 1, 9600960024),
   (200022, true, 52894053, 1, 384686693235),
   (200033, true, 31692900625, 391, 1481221490103600),
   (200046, false, 192027, 1, 24571107),
   (200078, true, 7448712768289, 2690, 19941570463812152337),
   (200123, false, 9249779, 15, 134024072644),
   (200130, false, 23261294, 27, 694648720304),
   (200166, true, 15245977, 8, 32275733309)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints1006

#print axioms CongruentPoints1006.on_curve
#print axioms CongruentPoints1006.indep
#print axioms CongruentPoints1006.count
