/-
  bsd/CongruentPoints783.lean — T39 goal G851: points for congruent curves in 155401–155600 with Tunnell A = 2B
  (n = 155414, 155431, 155454, 155490, 155527, 155530, 155554, 155589), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints783
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (155414, false, 1942114, 5, 4689644616),
   (155431, true, 211120567, 23, 2825373822264),
   (155454, true, 309819822, 37, 3963215163024),
   (155490, true, 237705885, 13, 3642418528425),
   (155527, true, 748225, 2, 359596935),
   (155530, false, 9720033986, 3515, 189449370428978088),
   (155554, true, 1877922, 1, 2564609664),
   (155589, true, 8995053, 1, 26973705492)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints783

#print axioms CongruentPoints783.on_curve
#print axioms CongruentPoints783.indep
#print axioms CongruentPoints783.count
